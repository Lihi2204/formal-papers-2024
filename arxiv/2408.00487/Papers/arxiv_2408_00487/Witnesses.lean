module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed Algebraic
Structure", arXiv:2408.00487 (staged source dated 2024-08-01), https://arxiv.org/abs/2408.00487v1.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_00487/README.md. -/

public import Papers.arxiv_2408_00487.Dynamics

/-!
# Concrete Counterexamples and Intended-Domain Witnesses

This module constructs concrete finite-graph witnesses establishing non-vacuity and sharpness for
the results and errata in Riccardo Bonetto and Hildeberto Jardón Kojakhmetov, *On the Eigenvalues
of Graphs with Mixed Algebraic Structure* (`arXiv:2408.00487`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **`prop1_scalar_symmetry_counterexample`** (`README.md#formalization-notes` §1, Proposition 1):
   non-degenerate
   connected `P₃` edge-split on `Fin 3` (`G = {{0, 1}}`, `H = {{1, 2}}`, trivial
   `aut(G) ∩ aut(H)`) showing `S = 2 • 1` is an invertible matrix symmetry of `M(ε)` for all
   `ε : ℝ` outside the permutation-matrix subgroup.
2. **`prop5_zero_bridge_psd_counterexample`** (`README.md#formalization-notes` §3, Proposition 5
   Bullet 1): `K₂ ⊔ P₃`
   on `Fin 5` with intra-component chord `H = {{2, 4}}` (`s = 0` bridges), proving
   `M(ε).PosSemidef`, `negEigenCount = 0`, `ODE.IsLyapunovStable`, and
   `¬ ODE.IsLocallyAsymptoticallyStable` for all `0 < ε < 1`.
3. **`prop5_complete_unstable_witness`** (Proposition 5 Bullet 1b): `K₂ ⊔ P₃` on `Fin 5` with
   bridge `H = {{0, 2}}` (`s = 1 > 0`), verifying `IsGradientUnstable` and
   `¬ ODE.IsLyapunovStable` for small `ε > 0`.
4. **`two_comp_noncomplete_stable_witness`** (Lemma 2 & Proposition 5 Bullet 2): two disjoint `C₄`
   components on `Fin 8` with 4 chords and 1 bridge (`s₁ = 2, s₂ = 2, s = 1`, `s² < s₁ s₂`),
   verifying `IsGradientAsymptoticallyStable`, `ODE.IsGloballyAsymptoticallyStableIn`, and
   `ODE.IsLocallyAsymptoticallyStable` for small `ε > 0`.
5. **`three_comp_noncomplete_stable_witness`** (Remark 3): three disjoint `P₃` components on `Fin 9`
   with 3 chords and 2 bridges, verifying `(reducedPerturbationMatrix G H).PosDef` and hence global
   and local asymptotic stability of $\dot{q} = -M(\varepsilon) q$ for small `ε > 0`.

## Source correspondence

- `arXiv:2408.00487`, Section 2: `prop1_scalar_symmetry_counterexample`.
- `arXiv:2408.00487`, Section 2.1: `two_comp_noncomplete_stable_witness`.
- `arXiv:2408.00487`, Section 3 (`\label{prop:2dyn}`, Remark 3):
  `prop5_zero_bridge_psd_counterexample`, `prop5_complete_unstable_witness`,
  `two_comp_noncomplete_stable_witness`, `three_comp_noncomplete_stable_witness`.

## Formalization Notes

See `README.md#formalization-notes` §§1, 3 for the mathematical discrepancies witnessed by
`prop1_scalar_symmetry_counterexample` and `prop5_zero_bridge_psd_counterexample`.
-/

public section

namespace Papers.arxiv_2408_00487

open Finset Matrix SimpleGraph

section Prop1Counterexample

private def p1GAdjB (i j : Fin 3) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0)

private def p1HAdjB (i j : Fin 3) : Bool :=
  (i == 1 && j == 2) || (i == 2 && j == 1)

private def p1G : SimpleGraph (Fin 3) where
  Adj i j := p1GAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private def p1H : SimpleGraph (Fin 3) where
  Adj i j := p1HAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

/-- Errata §1 counterexample (`sections/definitions.tex`, Proposition 1): on `Fin 3`, taking the
connected edge-disjoint decomposition `G = {{0, 1}}` and `H = {{1, 2}}` (`(G ⊔ H).Connected` and
trivial joint automorphism group `aut(G) ∩ aut(H) = {1}`), the scalar matrix `S = 2 • 1` is an
invertible matrix symmetry of `mixedMatrix G H ε` for every `ε : ℝ`, yet `S` is not any
permutation matrix `Matrix.permMatrixHom σ`. -/
theorem prop1_scalar_symmetry_counterexample :
    ∃ (G H : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (S : Matrix (Fin 3) (Fin 3) ℝ),
      G ≠ ⊥ ∧ H ≠ ⊥ ∧ Disjoint G H ∧ (G ⊔ H).Connected ∧
      (∀ σ : Equiv.Perm (Fin 3),
        (∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) →
        (∀ i j, H.Adj (σ i) (σ j) ↔ H.Adj i j) → σ = 1) ∧
      IsUnit S ∧
      (∀ ε : ℝ, IsMatrixSymmetry S (mixedMatrix G H ε)) ∧
      (∀ σ : Equiv.Perm (Fin 3), Matrix.permMatrixHom σ ≠ S) := by
  let dG : DecidableRel p1G.Adj := fun i j ↦ inferInstanceAs (Decidable (p1GAdjB i j = true))
  let dH : DecidableRel p1H.Adj := fun i j ↦ inferInstanceAs (Decidable (p1HAdjB i j = true))
  let S : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hGne : p1G ≠ ⊥ := fun h ↦ by
    have hadj : p1G.Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hHne : p1H ≠ ⊥ := fun h ↦ by
    have hadj : p1H.Adj 1 2 := by decide
    rw [h] at hadj; exact hadj
  have hdisj : Disjoint p1G p1H := by
    rw [disjoint_iff, SimpleGraph.ext_iff]
    funext i j
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false, not_and]
    revert i j; decide
  have hconn : (p1G ⊔ p1H).Connected := by
    have h01 : (p1G ⊔ p1H).Adj 0 1 := Or.inl (by decide)
    have h12 : (p1G ⊔ p1H).Adj 1 2 := Or.inr (by decide)
    have hreach : ∀ v : Fin 3, (p1G ⊔ p1H).Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have haut : ∀ σ : Equiv.Perm (Fin 3),
      (∀ i j, p1G.Adj (σ i) (σ j) ↔ p1G.Adj i j) →
      (∀ i j, p1H.Adj (σ i) (σ j) ↔ p1H.Adj i j) → σ = 1 := by
    intro σ hG hH
    have hg : p1GAdjB (σ 0) (σ 1) = true := (hG 0 1).mpr (by decide)
    have hh : p1HAdjB (σ 1) (σ 2) = true := (hH 1 2).mpr (by decide)
    have hinj : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    ext i
    simp only [p1GAdjB, p1HAdjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg hh
    rcases hg with (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rcases hh with (⟨h1', h2⟩ | ⟨h1', h2⟩) <;>
      fin_cases i <;> simp_all
  have hS_unit : IsUnit S := by
    refine ⟨⟨S, (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ), ?_, ?_⟩, rfl⟩
    · simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    · simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hS_sym : ∀ ε : ℝ, IsMatrixSymmetry S (mixedMatrix p1G p1H ε) := fun ε ↦
    isMatrixSymmetry_iff.mpr ⟨hS_unit, by
      simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]⟩
  have hS_perm : ∀ σ : Equiv.Perm (Fin 3), Matrix.permMatrixHom σ ≠ S := fun σ h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [S, permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    split_ifs at h00 <;> norm_num at h00
  exact ⟨p1G, p1H, dG, dH, S, hGne, hHne, hdisj, hconn, haut, hS_unit, hS_sym, hS_perm⟩

end Prop1Counterexample

section Prop5Fin5Witnesses

private def p5GAdjB (i j : Fin 5) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 3 && j == 4) || (i == 4 && j == 3)

private def p5HAdjB (i j : Fin 5) : Bool :=
  (i == 2 && j == 4) || (i == 4 && j == 2)

private def p5BridgeHAdjB (i j : Fin 5) : Bool :=
  (i == 0 && j == 2) || (i == 2 && j == 0)

private def p5G : SimpleGraph (Fin 5) where
  Adj i j := p5GAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private def p5H : SimpleGraph (Fin 5) where
  Adj i j := p5HAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private def p5BridgeH : SimpleGraph (Fin 5) where
  Adj i j := p5BridgeHAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private def p5CompId (v : Fin 5) : Fin 2 :=
  if v.val < 2 then 0 else 1

private lemma p5G_reachable_compId {u v : Fin 5} (h : p5G.Reachable u v) :
    p5CompId u = p5CompId v := by
  have hedge : ∀ a b : Fin 5, p5GAdjB a b = true → p5CompId a = p5CompId b := by decide
  have hwalk : ∀ {a b : Fin 5}, p5G.Walk a b → p5CompId a = p5CompId b := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  exact h.elim hwalk

private lemma p5G_components :
    let c₁ := p5G.connectedComponentMk 0
    let c₂ := p5G.connectedComponentMk 2
    c₁ ≠ c₂ ∧
      (∀ c : p5G.ConnectedComponent, c = c₁ ∨ c = c₂) ∧
      (∀ v : Fin 5, p5G.connectedComponentMk v = c₁ ↔ v.val < 2) ∧
      (∀ v : Fin 5, p5G.connectedComponentMk v = c₂ ↔ 2 ≤ v.val) ∧
      (∀ u v : Fin 5, p5G.connectedComponentMk u = c₁ → p5G.connectedComponentMk v = c₁ →
        u ≠ v → p5G.Adj u v) := by
  intro c₁ c₂
  have hne : c₁ ≠ c₂ := fun h ↦ by
    have hid := p5G_reachable_compId (ConnectedComponent.exact h)
    revert hid; decide
  have h01 : p5G.Adj 0 1 := show p5GAdjB 0 1 = true by decide
  have h23 : p5G.Adj 2 3 := show p5GAdjB 2 3 = true by decide
  have h34 : p5G.Adj 3 4 := show p5GAdjB 3 4 = true by decide
  have hv1_of : ∀ v : Fin 5, v.val < 2 → p5G.connectedComponentMk v = c₁ := fun v hv ↦ by
    fin_cases v
    · rfl
    · exact (ConnectedComponent.eq.mpr h01.reachable).symm
    all_goals exact absurd hv (by decide)
  have hv2_of : ∀ v : Fin 5, 2 ≤ v.val → p5G.connectedComponentMk v = c₂ := fun v hv ↦ by
    fin_cases v
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · rfl
    · exact (ConnectedComponent.eq.mpr h23.reachable).symm
    · exact (ConnectedComponent.eq.mpr (h23.reachable.trans h34.reachable)).symm
  have hv1 : ∀ v : Fin 5, p5G.connectedComponentMk v = c₁ ↔ v.val < 2 := fun v ↦ by
    refine ⟨fun h ↦ ?_, hv1_of v⟩
    by_contra hge
    exact hne (h.symm.trans (hv2_of v (by omega)))
  have hv2 : ∀ v : Fin 5, p5G.connectedComponentMk v = c₂ ↔ 2 ≤ v.val := fun v ↦ by
    refine ⟨fun h ↦ ?_, hv2_of v⟩
    by_contra hlt
    exact hne ((hv1_of v (by omega)).symm.trans h)
  have hcov : ∀ c : p5G.ConnectedComponent, c = c₁ ∨ c = c₂ := fun c ↦ by
    obtain ⟨v, rfl⟩ := Quot.exists_rep c
    by_cases hlt : v.val < 2
    · exact Or.inl ((hv1 v).mpr hlt)
    · exact Or.inr ((hv2 v).mpr (by omega))
  have hk2 : ∀ u v : Fin 5, p5G.connectedComponentMk u = c₁ →
      p5G.connectedComponentMk v = c₁ → u ≠ v → p5G.Adj u v := by
    intro u v hu hv huv
    rw [hv1] at hu hv
    fin_cases u <;> fin_cases v <;> simp_all [p5G, p5GAdjB]
  exact ⟨hne, hcov, hv1, hv2, hk2⟩

private lemma p5H_zero_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 5 × Fin 5 ↦
      p.1.val < 2 ∧ 2 ≤ p.2.val ∧ p5HAdjB p.1 p.2 = true).card = 0 := by
  decide

private lemma p5BridgeH_one_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 5 × Fin 5 ↦
      p.1.val < 2 ∧ 2 ≤ p.2.val ∧ p5BridgeHAdjB p.1 p.2 = true).card = 1 := by
  decide

/-- Errata §3 counterexample (`sections/dynamics.tex`, Proposition 5 Bullet 1):
on `Fin 5`, taking `G = K₂ ⊔ P₃` and `H = {{2, 4}}` (`c₁ = mk 0` complete, `H.edgeFinset.Nonempty`,
and zero inter-component bridges `s = 0`), for every `0 < ε < 1` the matrix `mixedMatrix G H ε`
is positive semidefinite (`negEigenCount = 0`), so the origin is Lyapunov stable
(`ODE.IsLyapunovStable`) rather than strictly unstable, while still failing local asymptotic
stability (`¬ ODE.IsLocallyAsymptoticallyStable`). -/
theorem prop5_zero_bridge_psd_counterexample :
    ∃ (G H : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (_ : DecidableEq G.ConnectedComponent) (c₁ c₂ : G.ConnectedComponent),
      G ≠ ⊥ ∧ H.edgeFinset.Nonempty ∧ Disjoint G H ∧
      c₁ ≠ c₂ ∧ (∀ c : G.ConnectedComponent, c = c₁ ∨ c = c₂) ∧
      (∀ u v : Fin 5, G.connectedComponentMk u = c₁ → G.connectedComponentMk v = c₁ →
        u ≠ v → G.Adj u v) ∧
      interComponentEdges G H c₁ c₂ = 0 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (mixedMatrix G H ε).PosSemidef ∧
          negEigenCount (isHermitian_mixedMatrix G H ε) = 0 ∧
          ODE.IsLyapunovStable (fun q : Fin 5 → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0 ∧
          ¬ODE.IsLocallyAsymptoticallyStable (fun q : Fin 5 → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0 := by
  classical
  let dG : DecidableRel p5G.Adj := fun i j ↦ inferInstanceAs (Decidable (p5GAdjB i j = true))
  let dH : DecidableRel p5H.Adj := fun i j ↦ inferInstanceAs (Decidable (p5HAdjB i j = true))
  let dc : DecidableEq p5G.ConnectedComponent := Classical.decEq _
  let c₁ := p5G.connectedComponentMk 0
  let c₂ := p5G.connectedComponentMk 2
  rcases p5G_components with ⟨hne, hcov, hv1, hv2, hk2⟩
  have hGne : p5G ≠ ⊥ := fun h ↦ by
    have hadj : p5G.Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hHne : p5H.edgeFinset.Nonempty :=
    ⟨s(2, 4), SimpleGraph.mem_edgeFinset.mpr (by decide)⟩
  have hdisj : Disjoint p5G p5H := by
    rw [disjoint_iff, SimpleGraph.ext_iff]
    funext i j
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false, not_and]
    revert i j; decide
  have hs0 : interComponentEdges p5G p5H c₁ c₂ = 0 := by
    have hc := card_orderedPairs_interComponent p5G p5H hne
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 5 × Fin 5 ↦
        p5G.connectedComponentMk p.1 = c₁ ∧ p5G.connectedComponentMk p.2 = c₂ ∧
          p5H.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 5 × Fin 5 ↦
          p.1.val < 2 ∧ 2 ≤ p.2.val ∧ p5HAdjB p.1 p.2 = true := by
      ext p
      dsimp only [c₁, c₂]
      simp only [Finset.mem_filter, hv1, hv2, p5H]
    rw [hfilt, p5H_zero_card] at hc
    exact hc.symm
  have hf0 : p5G.neighborFinset 0 = {1} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases b <;> decide
  have hf1 : p5G.neighborFinset 1 = {0} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases b <;> decide
  have hf2 : p5G.neighborFinset 2 = {3} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases b <;> decide
  have hf3 : p5G.neighborFinset 3 = {2, 4} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases b <;> decide
  have hf4 : p5G.neighborFinset 4 = {3} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases b <;> decide
  have hdeg : ∀ i : Fin 5, p5G.degree i = ![1, 1, 1, 2, 1] i := fun i ↦ by
    fin_cases i
    · simp [SimpleGraph.degree, hf0]
    · simp [SimpleGraph.degree, hf1]
    · simp [SimpleGraph.degree, hf2]
    · simp [SimpleGraph.degree, hf3]
    · simp [SimpleGraph.degree, hf4]
  have hquad_eq : ∀ ε : ℝ, ∀ q : Fin 5 → ℝ,
      q ⬝ᵥ (mixedMatrix p5G p5H ε *ᵥ q) =
        (q 0 - q 1) ^ 2 + 2 * (q 3 - (q 2 + q 4) / 2) ^ 2 +
          ((1 - ε) / 2) * (q 2 - q 4) ^ 2 + (ε / 2) * (q 2 + q 4) ^ 2 := fun ε q ↦ by
    rw [mixedMatrix_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix, Matrix.of_apply, hdeg]
    simp only [p5G, p5H, p5GAdjB, p5HAdjB]
    norm_num
    ring
  have hx0_ker : ∀ ε : ℝ, mixedMatrix p5G p5H ε *ᵥ ![1, 1, 0, 0, 0] = 0 := fun ε ↦ by
    ext i
    rw [mixedMatrix_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix, Matrix.of_apply, hdeg]
    fin_cases i <;> simp [p5G, p5H, p5GAdjB, p5HAdjB]
  refine ⟨p5G, p5H, dG, dH, dc, c₁, c₂, hGne, hHne, hdisj, hne, hcov, hk2, hs0,
    fun ε hε0 hε1 ↦ ?_⟩
  have hpsd : (mixedMatrix p5G p5H ε).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_mixedMatrix p5G p5H ε)
      fun q ↦ ?_
    simp only [star_trivial]
    rw [hquad_eq ε q]
    have h1 : 0 ≤ (1 - ε) / 2 := by linarith
    positivity
  have hneg0 : negEigenCount (isHermitian_mixedMatrix p5G p5H ε) = 0 :=
    (posSemidef_iff_negEigenCount_eq_zero (isHermitian_mixedMatrix p5G p5H ε)).mp hpsd
  have hlyap : ODE.IsLyapunovStable (fun q : Fin 5 → ℝ ↦ -(mixedMatrix p5G p5H ε *ᵥ q)) 0 :=
    isLyapunovStable_neg_mulVec_of_posSemidef hpsd
  have hnot_asymp : ¬ODE.IsLocallyAsymptoticallyStable
      (fun q : Fin 5 → ℝ ↦ -(mixedMatrix p5G p5H ε *ᵥ q)) 0 := by
    rw [isLocallyAsymptoticallyStable_neg_mulVec_iff_posDef (isHermitian_mixedMatrix p5G p5H ε)]
    intro hpd
    have hx_ne : (![1, 1, 0, 0, 0] : Fin 5 → ℝ) ≠ 0 := fun h ↦ by
      have h0 := congr_fun h 0
      norm_num at h0
    have hpos := hpd.dotProduct_mulVec_pos hx_ne
    rw [hx0_ker ε, dotProduct_zero] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  exact ⟨hpsd, hneg0, hlyap, hnot_asymp⟩

/-- Intended-domain witness for Proposition 5 Bullet 1b: on `Fin 5` with
`G = K₂ ⊔ P₃` and single inter-component bridge `H = {{0, 2}}` (`s = 1 > 0`), for all
sufficiently small `ε > 0`, `M(ε)` has a negative eigenvalue and `0` is not Lyapunov stable. -/
theorem prop5_complete_unstable_witness :
    ∃ (G H : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (_ : DecidableEq G.ConnectedComponent) (c₁ c₂ : G.ConnectedComponent),
      G ≠ ⊥ ∧ H ≠ ⊥ ∧ Disjoint G H ∧ (G ⊔ H).Connected ∧
      c₁ ≠ c₂ ∧ (∀ c : G.ConnectedComponent, c = c₁ ∨ c = c₂) ∧
      (∀ u v : Fin 5, G.connectedComponentMk u = c₁ → G.connectedComponentMk v = c₁ →
        u ≠ v → G.Adj u v) ∧
      0 < interComponentEdges G H c₁ c₂ ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        IsGradientUnstable (isHermitian_mixedMatrix G H ε) ∧
          ¬ODE.IsLyapunovStable (fun q : Fin 5 → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0 := by
  classical
  let dG : DecidableRel p5G.Adj := fun i j ↦ inferInstanceAs (Decidable (p5GAdjB i j = true))
  let dH : DecidableRel p5BridgeH.Adj :=
    fun i j ↦ inferInstanceAs (Decidable (p5BridgeHAdjB i j = true))
  let dc : DecidableEq p5G.ConnectedComponent := Classical.decEq _
  let c₁ := p5G.connectedComponentMk 0
  let c₂ := p5G.connectedComponentMk 2
  rcases p5G_components with ⟨hne, hcov, hv1, hv2, hk2⟩
  have hGne : p5G ≠ ⊥ := fun h ↦ by
    have hadj : p5G.Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hHne : p5BridgeH ≠ ⊥ := fun h ↦ by
    have hadj : p5BridgeH.Adj 0 2 := by decide
    rw [h] at hadj; exact hadj
  have hdisj : Disjoint p5G p5BridgeH := by
    rw [disjoint_iff, SimpleGraph.ext_iff]
    funext i j
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false, not_and]
    revert i j; decide
  have hconn : (p5G ⊔ p5BridgeH).Connected := by
    have h01 : (p5G ⊔ p5BridgeH).Adj 0 1 := Or.inl (by decide)
    have h02 : (p5G ⊔ p5BridgeH).Adj 0 2 := Or.inr (by decide)
    have h23 : (p5G ⊔ p5BridgeH).Adj 2 3 := Or.inl (by decide)
    have h34 : (p5G ⊔ p5BridgeH).Adj 3 4 := Or.inl (by decide)
    have hreach : ∀ v : Fin 5, (p5G ⊔ p5BridgeH).Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
      · exact h02.reachable.trans (h23.reachable.trans h34.reachable)
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hinter : 0 < interComponentEdges p5G p5BridgeH c₁ c₂ := by
    have hc := card_orderedPairs_interComponent p5G p5BridgeH hne
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 5 × Fin 5 ↦
        p5G.connectedComponentMk p.1 = c₁ ∧ p5G.connectedComponentMk p.2 = c₂ ∧
          p5BridgeH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 5 × Fin 5 ↦
          p.1.val < 2 ∧ 2 ≤ p.2.val ∧ p5BridgeHAdjB p.1 p.2 = true := by
      ext p
      dsimp only [c₁, c₂]
      simp only [Finset.mem_filter, hv1, hv2, p5BridgeH]
    rw [hfilt, p5BridgeH_one_card] at hc
    change 1 = interComponentEdges p5G p5BridgeH c₁ c₂ at hc
    omega
  exact ⟨p5G, p5BridgeH, dG, dH, dc, c₁, c₂, hGne, hHne, hdisj, hconn, hne, hcov, hk2, hinter,
    prop_two_comp_complete_unstable p5G p5BridgeH hdisj hne hcov (Or.inl hk2) hinter⟩

end Prop5Fin5Witnesses

section TwoAndThreeComponentWitnesses

private def twoGAdjB (i j : Fin 8) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 4 && j == 5) || (i == 5 && j == 4) ||
  (i == 5 && j == 6) || (i == 6 && j == 5) ||
  (i == 6 && j == 7) || (i == 7 && j == 6) ||
  (i == 7 && j == 4) || (i == 4 && j == 7)

private def twoHAdjB (i j : Fin 8) : Bool :=
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 1 && j == 3) || (i == 3 && j == 1) ||
  (i == 4 && j == 6) || (i == 6 && j == 4) ||
  (i == 5 && j == 7) || (i == 7 && j == 5) ||
  (i == 0 && j == 4) || (i == 4 && j == 0)

private def twoG : SimpleGraph (Fin 8) where
  Adj i j := twoGAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private def twoH : SimpleGraph (Fin 8) where
  Adj i j := twoHAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private def twoCompId (v : Fin 8) : Fin 2 :=
  if v.val < 4 then 0 else 1

private lemma twoG_reachable_compId {u v : Fin 8} (h : twoG.Reachable u v) :
    twoCompId u = twoCompId v := by
  have hedge : ∀ a b : Fin 8, twoGAdjB a b = true → twoCompId a = twoCompId b := by decide
  have hwalk : ∀ {a b : Fin 8}, twoG.Walk a b → twoCompId a = twoCompId b := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  exact h.elim hwalk

private lemma twoH_intra1_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
      p.1.val < 4 ∧ p.2.val < 4 ∧ twoHAdjB p.1 p.2 = true).card = 4 := by
  decide

private lemma twoH_intra2_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
      4 ≤ p.1.val ∧ 4 ≤ p.2.val ∧ twoHAdjB p.1 p.2 = true).card = 4 := by
  decide

private lemma twoH_inter_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
      p.1.val < 4 ∧ 4 ≤ p.2.val ∧ twoHAdjB p.1 p.2 = true).card = 1 := by
  decide

/-- Intended-domain witness for Lemma 2 and Proposition 5 Bullet 2: on `Fin 8`, two disjoint
`C₄` components (both non-complete) with 4 chords
and 1 inter-component bridge `{0, 4}` (`s₁ = 2`, `s₂ = 2`, `s = 1`, `s² < s₁ s₂`) yield
`IsGradientAsymptoticallyStable`, `ODE.IsGloballyAsymptoticallyStableIn`, and
`ODE.IsLocallyAsymptoticallyStable` at `0` for all sufficiently small `ε > 0`. -/
theorem two_comp_noncomplete_stable_witness :
    ∃ (G H : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (_ : DecidableEq G.ConnectedComponent) (c₁ c₂ : G.ConnectedComponent),
      G ≠ ⊥ ∧ H ≠ ⊥ ∧ Disjoint G H ∧ (G ⊔ H).Connected ∧
      c₁ ≠ c₂ ∧ (∀ c : G.ConnectedComponent, c = c₁ ∨ c = c₂) ∧
      (¬∀ u v : Fin 8, G.connectedComponentMk u = c₁ → G.connectedComponentMk v = c₁ →
        u ≠ v → G.Adj u v) ∧
      (¬∀ u v : Fin 8, G.connectedComponentMk u = c₂ → G.connectedComponentMk v = c₂ →
        u ≠ v → G.Adj u v) ∧
      intraComponentEdges G H c₁ = 2 ∧
      intraComponentEdges G H c₂ = 2 ∧
      interComponentEdges G H c₁ c₂ = 1 ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        IsGradientAsymptoticallyStable (mixedMatrix G H ε) ∧
          ODE.IsGloballyAsymptoticallyStableIn
            (fun q : Fin 8 → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) Set.univ 0 ∧
          ODE.IsLocallyAsymptoticallyStable
            (fun q : Fin 8 → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0 := by
  classical
  let dG : DecidableRel twoG.Adj := fun i j ↦ inferInstanceAs (Decidable (twoGAdjB i j = true))
  let dH : DecidableRel twoH.Adj := fun i j ↦ inferInstanceAs (Decidable (twoHAdjB i j = true))
  let dc : DecidableEq twoG.ConnectedComponent := Classical.decEq _
  let c₁ := twoG.connectedComponentMk 0
  let c₂ := twoG.connectedComponentMk 4
  have hne : c₁ ≠ c₂ := fun h ↦ by
    have hid := twoG_reachable_compId (ConnectedComponent.exact h)
    revert hid; decide
  have h01 : twoG.Adj 0 1 := by decide
  have h12 : twoG.Adj 1 2 := by decide
  have h23 : twoG.Adj 2 3 := by decide
  have h45 : twoG.Adj 4 5 := by decide
  have h56 : twoG.Adj 5 6 := by decide
  have h67 : twoG.Adj 6 7 := by decide
  have hv1_of : ∀ v : Fin 8, v.val < 4 → twoG.connectedComponentMk v = c₁ := fun v hv ↦ by
    fin_cases v
    · rfl
    · exact (ConnectedComponent.eq.mpr h01.reachable).symm
    · exact (ConnectedComponent.eq.mpr (h01.reachable.trans h12.reachable)).symm
    · exact (ConnectedComponent.eq.mpr
        (h01.reachable.trans (h12.reachable.trans h23.reachable))).symm
    all_goals exact absurd hv (by decide)
  have hv2_of : ∀ v : Fin 8, 4 ≤ v.val → twoG.connectedComponentMk v = c₂ := fun v hv ↦ by
    fin_cases v
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · rfl
    · exact (ConnectedComponent.eq.mpr h45.reachable).symm
    · exact (ConnectedComponent.eq.mpr (h45.reachable.trans h56.reachable)).symm
    · exact (ConnectedComponent.eq.mpr
        (h45.reachable.trans (h56.reachable.trans h67.reachable))).symm
  have hv1 : ∀ v : Fin 8, twoG.connectedComponentMk v = c₁ ↔ v.val < 4 := fun v ↦ by
    refine ⟨fun h ↦ ?_, hv1_of v⟩
    by_contra hge
    exact hne (h.symm.trans (hv2_of v (by omega)))
  have hv2 : ∀ v : Fin 8, twoG.connectedComponentMk v = c₂ ↔ 4 ≤ v.val := fun v ↦ by
    refine ⟨fun h ↦ ?_, hv2_of v⟩
    by_contra hlt
    exact hne ((hv1_of v (by omega)).symm.trans h)
  have hcov : ∀ c : twoG.ConnectedComponent, c = c₁ ∨ c = c₂ := fun c ↦ by
    obtain ⟨v, rfl⟩ := Quot.exists_rep c
    by_cases hlt : v.val < 4
    · exact Or.inl ((hv1 v).mpr hlt)
    · exact Or.inr ((hv2 v).mpr (by omega))
  have hGne : twoG ≠ ⊥ := fun h ↦ by
    have hadj : twoG.Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hHne : twoH ≠ ⊥ := fun h ↦ by
    have hadj : twoH.Adj 0 4 := by decide
    rw [h] at hadj; exact hadj
  have hdisj : Disjoint twoG twoH := by
    rw [disjoint_iff, SimpleGraph.ext_iff]
    funext i j
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false, not_and]
    revert i j; decide
  have hconn : (twoG ⊔ twoH).Connected := by
    have g01 : (twoG ⊔ twoH).Adj 0 1 := Or.inl h01
    have g12 : (twoG ⊔ twoH).Adj 1 2 := Or.inl h12
    have g23 : (twoG ⊔ twoH).Adj 2 3 := Or.inl h23
    have h04 : (twoG ⊔ twoH).Adj 0 4 := Or.inr (by decide)
    have g45 : (twoG ⊔ twoH).Adj 4 5 := Or.inl h45
    have g56 : (twoG ⊔ twoH).Adj 5 6 := Or.inl h56
    have g67 : (twoG ⊔ twoH).Adj 6 7 := Or.inl h67
    have hreach : ∀ v : Fin 8, (twoG ⊔ twoH).Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact g01.reachable
      · exact g01.reachable.trans g12.reachable
      · exact g01.reachable.trans (g12.reachable.trans g23.reachable)
      · exact h04.reachable
      · exact h04.reachable.trans g45.reachable
      · exact h04.reachable.trans (g45.reachable.trans g56.reachable)
      · exact h04.reachable.trans (g45.reachable.trans (g56.reachable.trans g67.reachable))
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hnc1 : ¬∀ u v : Fin 8, twoG.connectedComponentMk u = c₁ →
      twoG.connectedComponentMk v = c₁ → u ≠ v → twoG.Adj u v := fun h ↦ by
    have h02 : twoG.Adj 0 2 := h 0 2 ((hv1 0).mpr (by decide)) ((hv1 2).mpr (by decide)) (by decide)
    revert h02; decide
  have hnc2 : ¬∀ u v : Fin 8, twoG.connectedComponentMk u = c₂ →
      twoG.connectedComponentMk v = c₂ → u ≠ v → twoG.Adj u v := fun h ↦ by
    have h46 : twoG.Adj 4 6 := h 4 6 ((hv2 4).mpr (by decide)) ((hv2 6).mpr (by decide)) (by decide)
    revert h46; decide
  have hs1 : intraComponentEdges twoG twoH c₁ = 2 := by
    have hc := card_orderedPairs_intraComponent twoG twoH c₁
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
        twoG.connectedComponentMk p.1 = c₁ ∧ twoG.connectedComponentMk p.2 = c₁ ∧
          twoH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
          p.1.val < 4 ∧ p.2.val < 4 ∧ twoHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv1, twoH]
    rw [hfilt, twoH_intra1_card] at hc
    omega
  have hs2 : intraComponentEdges twoG twoH c₂ = 2 := by
    have hc := card_orderedPairs_intraComponent twoG twoH c₂
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
        twoG.connectedComponentMk p.1 = c₂ ∧ twoG.connectedComponentMk p.2 = c₂ ∧
          twoH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
          4 ≤ p.1.val ∧ 4 ≤ p.2.val ∧ twoHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv2, twoH]
    rw [hfilt, twoH_intra2_card] at hc
    omega
  have hs : interComponentEdges twoG twoH c₁ c₂ = 1 := by
    have hc := card_orderedPairs_interComponent twoG twoH hne
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
        twoG.connectedComponentMk p.1 = c₁ ∧ twoG.connectedComponentMk p.2 = c₂ ∧
          twoH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 8 × Fin 8 ↦
          p.1.val < 4 ∧ 4 ≤ p.2.val ∧ twoHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv1, hv2, twoH]
    rw [hfilt, twoH_inter_card] at hc
    omega
  have hquad : interComponentEdges twoG twoH c₁ c₂ ^ 2 <
      intraComponentEdges twoG twoH c₁ * intraComponentEdges twoG twoH c₂ := by
    rw [hs, hs1, hs2]; norm_num
  exact ⟨twoG, twoH, dG, dH, dc, c₁, c₂, hGne, hHne, hdisj, hconn, hne, hcov, hnc1, hnc2,
    hs1, hs2, hs, prop_two_comp_noncomplete_stable twoG twoH hne hcov hquad⟩

private def threeGAdjB (i j : Fin 9) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 3 && j == 4) || (i == 4 && j == 3) ||
  (i == 4 && j == 5) || (i == 5 && j == 4) ||
  (i == 6 && j == 7) || (i == 7 && j == 6) ||
  (i == 7 && j == 8) || (i == 8 && j == 7)

private def threeHAdjB (i j : Fin 9) : Bool :=
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 3 && j == 5) || (i == 5 && j == 3) ||
  (i == 6 && j == 8) || (i == 8 && j == 6) ||
  (i == 0 && j == 3) || (i == 3 && j == 0) ||
  (i == 3 && j == 6) || (i == 6 && j == 3)

private def threeG : SimpleGraph (Fin 9) where
  Adj i j := threeGAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private def threeH : SimpleGraph (Fin 9) where
  Adj i j := threeHAdjB i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private def threeCompId (v : Fin 9) : Fin 3 :=
  if v.val < 3 then 0 else if v.val < 6 then 1 else 2

private lemma threeG_reachable_compId {u v : Fin 9} (h : threeG.Reachable u v) :
    threeCompId u = threeCompId v := by
  have hedge : ∀ a b : Fin 9, threeGAdjB a b = true → threeCompId a = threeCompId b := by decide
  have hwalk : ∀ {a b : Fin 9}, threeG.Walk a b → threeCompId a = threeCompId b := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  exact h.elim hwalk

private lemma three_size1_card :
    (Finset.univ.filter fun v : Fin 9 ↦ v.val < 3).card = 3 := by decide
private lemma three_size2_card :
    (Finset.univ.filter fun v : Fin 9 ↦ 3 ≤ v.val ∧ v.val < 6).card = 3 := by decide
private lemma three_size3_card :
    (Finset.univ.filter fun v : Fin 9 ↦ 6 ≤ v.val).card = 3 := by decide
private lemma threeH_intra1_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
      p.1.val < 3 ∧ p.2.val < 3 ∧ threeHAdjB p.1 p.2 = true).card = 2 := by decide
private lemma threeH_intra2_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
      (3 ≤ p.1.val ∧ p.1.val < 6) ∧ (3 ≤ p.2.val ∧ p.2.val < 6) ∧
        threeHAdjB p.1 p.2 = true).card = 2 := by decide
private lemma threeH_intra3_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
      6 ≤ p.1.val ∧ 6 ≤ p.2.val ∧ threeHAdjB p.1 p.2 = true).card = 2 := by decide
private lemma threeH_inter12_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
      p.1.val < 3 ∧ (3 ≤ p.2.val ∧ p.2.val < 6) ∧ threeHAdjB p.1 p.2 = true).card = 1 := by
  decide
private lemma threeH_inter23_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
      (3 ≤ p.1.val ∧ p.1.val < 6) ∧ 6 ≤ p.2.val ∧ threeHAdjB p.1 p.2 = true).card = 1 := by
  decide
private lemma threeH_inter13_card :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
      p.1.val < 3 ∧ 6 ≤ p.2.val ∧ threeHAdjB p.1 p.2 = true).card = 0 := by decide

/-- Intended-domain witness for Remark 3 (`dynamics.tex:46-48`): on `Fin 9`, three disjoint `P₃`
components (`0-1-2`, `3-4-5`, `6-7-8`) with chords `{0, 2}`, `{3, 5}`, `{6, 8}` and bridges
`{0, 3}`, `{3, 6}` yield a positive definite `3 × 3` `reducedPerturbationMatrix G H` (quadratic
form `(1 / 3) * (u c₁ ^ 2 + (u c₁ + u c₂) ^ 2 + (u c₂ + u c₃) ^ 2 + u c₃ ^ 2)`), implying both
`ODE.IsGloballyAsymptoticallyStableIn` and `ODE.IsLocallyAsymptoticallyStable` at `0` for
$\dot{q} = -M(\varepsilon) q$ when `ε > 0` is sufficiently small. -/
theorem three_comp_noncomplete_stable_witness :
    ∃ (G H : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (_ : DecidableEq G.ConnectedComponent),
      G ≠ ⊥ ∧ H ≠ ⊥ ∧ Disjoint G H ∧ (G ⊔ H).Connected ∧
      Fintype.card G.ConnectedComponent = 3 ∧
      (reducedPerturbationMatrix G H).PosDef ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ODE.IsGloballyAsymptoticallyStableIn
          (fun q : Fin 9 → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) Set.univ 0 ∧
        ODE.IsLocallyAsymptoticallyStable
          (fun q : Fin 9 → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0 := by
  classical
  let dG : DecidableRel threeG.Adj := fun i j ↦ inferInstanceAs (Decidable (threeGAdjB i j = true))
  let dH : DecidableRel threeH.Adj := fun i j ↦ inferInstanceAs (Decidable (threeHAdjB i j = true))
  let dc : DecidableEq threeG.ConnectedComponent := Classical.decEq _
  let c₁ := threeG.connectedComponentMk 0
  let c₂ := threeG.connectedComponentMk 3
  let c₃ := threeG.connectedComponentMk 6
  have hne12 : c₁ ≠ c₂ := fun h ↦ by
    have hid := threeG_reachable_compId (ConnectedComponent.exact h)
    revert hid; decide
  have hne23 : c₂ ≠ c₃ := fun h ↦ by
    have hid := threeG_reachable_compId (ConnectedComponent.exact h)
    revert hid; decide
  have hne13 : c₁ ≠ c₃ := fun h ↦ by
    have hid := threeG_reachable_compId (ConnectedComponent.exact h)
    revert hid; decide
  have g01 : threeG.Adj 0 1 := by decide
  have g12 : threeG.Adj 1 2 := by decide
  have g34 : threeG.Adj 3 4 := by decide
  have g45 : threeG.Adj 4 5 := by decide
  have g67 : threeG.Adj 6 7 := by decide
  have g78 : threeG.Adj 7 8 := by decide
  have hv1_of : ∀ v : Fin 9, v.val < 3 → threeG.connectedComponentMk v = c₁ := fun v hv ↦ by
    fin_cases v
    · rfl
    · exact (ConnectedComponent.eq.mpr g01.reachable).symm
    · exact (ConnectedComponent.eq.mpr (g01.reachable.trans g12.reachable)).symm
    all_goals exact absurd hv (by decide)
  have hv2_of : ∀ v : Fin 9, (3 ≤ v.val ∧ v.val < 6) →
      threeG.connectedComponentMk v = c₂ := fun v hv ↦ by
    fin_cases v
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · rfl
    · exact (ConnectedComponent.eq.mpr g34.reachable).symm
    · exact (ConnectedComponent.eq.mpr (g34.reachable.trans g45.reachable)).symm
    all_goals exact absurd hv (by decide)
  have hv3_of : ∀ v : Fin 9, 6 ≤ v.val → threeG.connectedComponentMk v = c₃ := fun v hv ↦ by
    fin_cases v
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · rfl
    · exact (ConnectedComponent.eq.mpr g67.reachable).symm
    · exact (ConnectedComponent.eq.mpr (g67.reachable.trans g78.reachable)).symm
  have hv1 : ∀ v : Fin 9, threeG.connectedComponentMk v = c₁ ↔ v.val < 3 := fun v ↦ by
    refine ⟨fun h ↦ ?_, hv1_of v⟩
    by_contra hge
    by_cases hlt6 : v.val < 6
    · exact hne12 (h.symm.trans (hv2_of v ⟨by omega, hlt6⟩))
    · exact hne13 (h.symm.trans (hv3_of v (by omega)))
  have hv2 : ∀ v : Fin 9, threeG.connectedComponentMk v = c₂ ↔ 3 ≤ v.val ∧ v.val < 6 :=
    fun v ↦ by
    refine ⟨fun h ↦ ?_, hv2_of v⟩
    by_contra hnot
    by_cases hlt3 : v.val < 3
    · exact hne12 ((hv1_of v hlt3).symm.trans h)
    · exact hne23 (h.symm.trans (hv3_of v (by omega)))
  have hv3 : ∀ v : Fin 9, threeG.connectedComponentMk v = c₃ ↔ 6 ≤ v.val := fun v ↦ by
    refine ⟨fun h ↦ ?_, hv3_of v⟩
    by_contra hlt6
    by_cases hlt3 : v.val < 3
    · exact hne13 ((hv1_of v hlt3).symm.trans h)
    · exact hne23 ((hv2_of v ⟨by omega, by omega⟩).symm.trans h)
  have hcov : ∀ c : threeG.ConnectedComponent, c = c₁ ∨ c = c₂ ∨ c = c₃ := fun c ↦ by
    obtain ⟨v, rfl⟩ := Quot.exists_rep c
    by_cases hlt3 : v.val < 3
    · exact Or.inl ((hv1 v).mpr hlt3)
    · by_cases hlt6 : v.val < 6
      · exact Or.inr (Or.inl ((hv2 v).mpr ⟨by omega, hlt6⟩))
      · exact Or.inr (Or.inr ((hv3 v).mpr (by omega)))
  have huniv : (Finset.univ : Finset threeG.ConnectedComponent) = {c₁, c₂, c₃} := by
    ext c; simp [hcov c]
  have hcard_cc : Fintype.card threeG.ConnectedComponent = 3 := by
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem, Finset.card_pair hne23]
    simp [hne12, hne13]
  have hn1 : Fintype.card {v : Fin 9 // threeG.connectedComponentMk v = c₁} = 3 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun v : Fin 9 ↦ threeG.connectedComponentMk v = c₁) =
        Finset.univ.filter fun v : Fin 9 ↦ v.val < 3 := by
      ext v; simp [hv1]
    rw [hfilt, three_size1_card]
  have hn2 : Fintype.card {v : Fin 9 // threeG.connectedComponentMk v = c₂} = 3 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun v : Fin 9 ↦ threeG.connectedComponentMk v = c₂) =
        Finset.univ.filter fun v : Fin 9 ↦ 3 ≤ v.val ∧ v.val < 6 := by
      ext v; simp [hv2]
    rw [hfilt, three_size2_card]
  have hn3 : Fintype.card {v : Fin 9 // threeG.connectedComponentMk v = c₃} = 3 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun v : Fin 9 ↦ threeG.connectedComponentMk v = c₃) =
        Finset.univ.filter fun v : Fin 9 ↦ 6 ≤ v.val := by
      ext v; simp [hv3]
    rw [hfilt, three_size3_card]
  have hs1 : intraComponentEdges threeG threeH c₁ = 1 := by
    have hc := card_orderedPairs_intraComponent threeG threeH c₁
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
        threeG.connectedComponentMk p.1 = c₁ ∧ threeG.connectedComponentMk p.2 = c₁ ∧
          threeH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
          p.1.val < 3 ∧ p.2.val < 3 ∧ threeHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv1, threeH]
    rw [hfilt, threeH_intra1_card] at hc; omega
  have hs2 : intraComponentEdges threeG threeH c₂ = 1 := by
    have hc := card_orderedPairs_intraComponent threeG threeH c₂
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
        threeG.connectedComponentMk p.1 = c₂ ∧ threeG.connectedComponentMk p.2 = c₂ ∧
          threeH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
          (3 ≤ p.1.val ∧ p.1.val < 6) ∧ (3 ≤ p.2.val ∧ p.2.val < 6) ∧
            threeHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv2, threeH]
    rw [hfilt, threeH_intra2_card] at hc; omega
  have hs3 : intraComponentEdges threeG threeH c₃ = 1 := by
    have hc := card_orderedPairs_intraComponent threeG threeH c₃
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
        threeG.connectedComponentMk p.1 = c₃ ∧ threeG.connectedComponentMk p.2 = c₃ ∧
          threeH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
          6 ≤ p.1.val ∧ 6 ≤ p.2.val ∧ threeHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv3, threeH]
    rw [hfilt, threeH_intra3_card] at hc; omega
  have hs12 : interComponentEdges threeG threeH c₁ c₂ = 1 := by
    have hc := card_orderedPairs_interComponent threeG threeH hne12
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
        threeG.connectedComponentMk p.1 = c₁ ∧ threeG.connectedComponentMk p.2 = c₂ ∧
          threeH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
          p.1.val < 3 ∧ (3 ≤ p.2.val ∧ p.2.val < 6) ∧ threeHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv1, hv2, threeH]
    rw [hfilt, threeH_inter12_card] at hc; omega
  have hs23 : interComponentEdges threeG threeH c₂ c₃ = 1 := by
    have hc := card_orderedPairs_interComponent threeG threeH hne23
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
        threeG.connectedComponentMk p.1 = c₂ ∧ threeG.connectedComponentMk p.2 = c₃ ∧
          threeH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
          (3 ≤ p.1.val ∧ p.1.val < 6) ∧ 6 ≤ p.2.val ∧ threeHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv2, hv3, threeH]
    rw [hfilt, threeH_inter23_card] at hc; omega
  have hs13 : interComponentEdges threeG threeH c₁ c₃ = 0 := by
    have hc := card_orderedPairs_interComponent threeG threeH hne13
    have hfilt : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
        threeG.connectedComponentMk p.1 = c₁ ∧ threeG.connectedComponentMk p.2 = c₃ ∧
          threeH.Adj p.1 p.2) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin 9 × Fin 9 ↦
          p.1.val < 3 ∧ 6 ≤ p.2.val ∧ threeHAdjB p.1 p.2 = true := by
      ext p; simp only [Finset.mem_filter, hv1, hv3, threeH]
    rw [hfilt, threeH_inter13_card] at hc; omega
  let K := reducedPerturbationMatrix threeG threeH
  have hK11 : K c₁ c₁ = 2 / 3 := by simp [K, hs1, hn1]
  have hK22 : K c₂ c₂ = 2 / 3 := by simp [K, hs2, hn2]
  have hK33 : K c₃ c₃ = 2 / 3 := by simp [K, hs3, hn3]
  have hK12 : K c₁ c₂ = 1 / 3 := by simp [K, hne12, hs12, hn1, hn2]
  have hK23 : K c₂ c₃ = 1 / 3 := by simp [K, hne23, hs23, hn2, hn3]
  have hK13 : K c₁ c₃ = 0 := by simp [K, hne13, hs13]
  have hK21 : K c₂ c₁ = 1 / 3 :=
    (isSymm_reducedPerturbationMatrix threeG threeH).apply c₁ c₂ |>.trans hK12
  have hK32 : K c₃ c₂ = 1 / 3 :=
    (isSymm_reducedPerturbationMatrix threeG threeH).apply c₂ c₃ |>.trans hK23
  have hK31 : K c₃ c₁ = 0 :=
    (isSymm_reducedPerturbationMatrix threeG threeH).apply c₁ c₃ |>.trans hK13
  have hKpd : (reducedPerturbationMatrix threeG threeH).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_reducedPerturbationMatrix threeG threeH) fun u hu ↦ ?_
    simp only [star_trivial]
    have hsum : ∀ f : threeG.ConnectedComponent → ℝ, ∑ c, f c = f c₁ + f c₂ + f c₃ := by
      intro f
      rw [huniv, Finset.sum_insert, Finset.sum_pair hne23, ← add_assoc]
      simp [hne12, hne13]
    have hquad : u ⬝ᵥ (K *ᵥ u) =
        (1 / 3 : ℝ) * (u c₁ ^ 2 + (u c₁ + u c₂) ^ 2 + (u c₂ + u c₃) ^ 2 + u c₃ ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, hsum, hK11, hK12, hK13, hK21, hK22, hK23,
        hK31, hK32, hK33]
      ring
    change 0 < u ⬝ᵥ (K *ᵥ u)
    rw [hquad]
    by_contra hle
    have h0 : u c₁ ^ 2 + (u c₁ + u c₂) ^ 2 + (u c₂ + u c₃) ^ 2 + u c₃ ^ 2 ≤ 0 := by linarith
    have hu1 : u c₁ = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg (u c₁ + u c₂), sq_nonneg (u c₂ + u c₃), sq_nonneg (u c₃)])
      (sq_nonneg _))
    have hu12 : u c₁ + u c₂ = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg (u c₁), sq_nonneg (u c₂ + u c₃), sq_nonneg (u c₃)])
      (sq_nonneg _))
    have hu3 : u c₃ = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg (u c₁), sq_nonneg (u c₁ + u c₂), sq_nonneg (u c₂ + u c₃)])
      (sq_nonneg _))
    have hu2 : u c₂ = 0 := by linarith
    apply hu
    ext c
    rcases hcov c with rfl | rfl | rfl <;> simp [hu1, hu2, hu3]
  have hGne : threeG ≠ ⊥ := fun h ↦ by
    have hadj : threeG.Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hHne : threeH ≠ ⊥ := fun h ↦ by
    have hadj : threeH.Adj 0 3 := by decide
    rw [h] at hadj; exact hadj
  have hdisj : Disjoint threeG threeH := by
    rw [disjoint_iff, SimpleGraph.ext_iff]
    funext i j
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false, not_and]
    revert i j; decide
  have hconn : (threeG ⊔ threeH).Connected := by
    have a01 : (threeG ⊔ threeH).Adj 0 1 := Or.inl g01
    have a12 : (threeG ⊔ threeH).Adj 1 2 := Or.inl g12
    have a03 : (threeG ⊔ threeH).Adj 0 3 := Or.inr (by decide)
    have a34 : (threeG ⊔ threeH).Adj 3 4 := Or.inl g34
    have a45 : (threeG ⊔ threeH).Adj 4 5 := Or.inl g45
    have a36 : (threeG ⊔ threeH).Adj 3 6 := Or.inr (by decide)
    have a67 : (threeG ⊔ threeH).Adj 6 7 := Or.inl g67
    have a78 : (threeG ⊔ threeH).Adj 7 8 := Or.inl g78
    have hreach : ∀ v : Fin 9, (threeG ⊔ threeH).Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact a01.reachable
      · exact a01.reachable.trans a12.reachable
      · exact a03.reachable
      · exact a03.reachable.trans a34.reachable
      · exact a03.reachable.trans (a34.reachable.trans a45.reachable)
      · exact a03.reachable.trans a36.reachable
      · exact a03.reachable.trans (a36.reachable.trans a67.reachable)
      · exact a03.reachable.trans (a36.reachable.trans (a67.reachable.trans a78.reachable))
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  exact ⟨threeG, threeH, dG, dH, dc, hGne, hHne, hdisj, hconn, hcard_cc, hKpd,
    (remark_multi_comp_gradient_stability threeG threeH).1 hKpd⟩

end TwoAndThreeComponentWitnesses

end Papers.arxiv_2408_00487
