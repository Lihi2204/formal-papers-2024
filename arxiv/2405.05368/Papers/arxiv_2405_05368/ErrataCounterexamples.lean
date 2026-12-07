module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05368.Basic
public import Papers.arxiv_2405_05368.CubePathGenus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancy Counterexamples and Hypothesis-Sharpness Witnesses

Formal compiling counterexamples and sharpness witnesses for Marietta Galea and John Baptist Gauci,
*"The minimum orientable genus of the repeated Cartesian product of graphs"* (`arXiv:2405.05368v2`,
`GaleaGauci-final-arxiv.tex`), distinguishing strictly between compiled-source statement
discrepancies on non-degenerate graphs and hypothesis-sharpness witnesses for the Lean API.

## Main declarations

### Compiled-source statement discrepancies
* `erratum_whiteProp_repEvenPath`: refutes the repeated-path genus formula when applied to
  `repEvenPath` ($\Box_{\alpha=1}^j P_{2m_\alpha}$) rather than `repPath`
  ($\Box_{\alpha=1}^j P_{m_\alpha}$) at $j = 3$, $m = (2, 2, 2)$ ($P_4 \square P_4 \square P_4$).
* `erratum_whiteProp_repCube_missing_r`, `erratum_whiteProp_repCube_K44`: refute the repeated
  complete-bipartite genus formula with $(j - 4)$ in place of $(jr - 4)$ on
  $Q_2^{(2)} = K_{2,2} \square K_{2,2}$ and $Q_1^{(4)} = K_{4,4}$.
* `badK44Rot`, `erratum_whitePartition_universal_K44`: construct a quadrilateral rotation system on
  $K_{4,4}$ in which every pair of faces shares a vertex, refuting a universal reading over all
  quadrilateral embeddings of $K_{2r,2r}$ at $r = 2$.

### Hypothesis-sharpness and boundary-convention witnesses
* `sharpness_isBipartite_boxProd_empty`: shows `[Nonempty V]` in `isBipartite_boxProd_iff` cannot
  be dropped.
* `c4SumC4Rot`, `sharpness_isQuadRotation_disconnected`: show `G.Connected` in
  `graphGenus_eq_of_isQuadRotation` cannot be dropped on `C_4 ⊕g C_4`.
* `sharpness_isQuadRotation_edgeless`: shows `Nonempty G.Dart` in `graphGenus_eq_of_isQuadRotation`
  cannot be dropped on the edgeless graph `K_1`.
* `sharpness_repCube_r_zero`: shows the positive-order hypothesis `1 ≤ r` on $K_{r,r}$ cannot be
  dropped at `r = 0`.
* `sharpness_cubeCycle_s_eq_one`: shows `2 ≤ s` in the `Q_i^{(2r)} □ C_{2s}` genus formula is sharp
  at `s = 1`, where `cycleGraph 2 ≃g pathGraph 2` has `1` edge and `repCube 1 2 □ cycleGraph 2` has
  orientable genus `0`.

### Joint-hypothesis non-vacuity witnesses
* `nonvacuity_additionalQuadFaces`: instantiates four-edge handle surgery (`additionalQuadFaces`)
  on the connected bipartite prism `cycleGraph 4 □ pathGraph 3` (`12` vertices, `20` edges,
  quadrilateral rotation system with `10` faces and genus `0`) across two vertex-disjoint,
  non-adjacent quadrilateral end faces, yielding a graph rotation system with `12` quadrilateral
  faces and rotation genus `1`.
* `nonvacuity_mainGenusFormulas`: instantiates the main orientable genus formulas at `i = 1`,
  `r = 2`, `j = 1` on connected non-degenerate graphs (`repCube 1 4 □ cycleGraph 4`,
  `repCube 1 4 □ repCycle 1 (fun _ ↦ 2)`,
  `repCycle 1 (fun _ ↦ 2) □ completeBipartiteGraph (Fin 4) (Fin 4)` in the Pisanski-excluded
  regime `r = 2 > 1 = j`, `repCube 1 4 □ pathGraph 2`, `repCube 1 4 □ pathGraph 4`, and
  `repCube 1 4 □ repEvenPath 1 (fun _ ↦ 2)`).

## Source correspondence

* **White Proposition, Item 1** (`GaleaGauci-final-arxiv.tex`, L218–221): L219 writes
  `H_j = \reppath{j}` ($\Box_{\alpha=1}^j P_{2m_\alpha}$, `repEvenPath`) instead of
  $\Box_{\alpha=1}^j P_{m_\alpha}$ (`repPath`, introduced on L184); witnessed by
  `erratum_whiteProp_repEvenPath`.
* **White Proposition, Item 3** (`GaleaGauci-final-arxiv.tex`, L223): writes $(j - 4)$ instead of
  $(jr - 4)$; witnessed by `erratum_whiteProp_repCube_missing_r` and
  `erratum_whiteProp_repCube_K44` (with `sharpness_repCube_r_zero` witnessing `1 ≤ r`).
* **White Partition Proposition `\label{lem:WhitePartitionK2s2s}`** (`GaleaGauci-final-arxiv.tex`,
  L234–236): universal wording over quadrilateral embeddings of $K_{2r,2r}$ versus the existential
  statement for Ringel's embedding proved in `RingelWhite.lean`; witnessed by
  `erratum_whitePartition_universal_K44`.
* **Section 2 & Section 3 API sharpness** (`GaleaGauci-final-arxiv.tex`, `\label{thm:prodBip}`
  L198–199 explicitly assuming non-empty graphs; `\label{thm:genus}` L209–211;
  `\label{thm:genus2jCubeC2s}` and `\label{cor:genusRepK2r2rP2s}` L324): witnessed by
  `sharpness_isBipartite_boxProd_empty`, `sharpness_isQuadRotation_disconnected`,
  `sharpness_isQuadRotation_edgeless`, and `sharpness_cubeCycle_s_eq_one`.
* **Four-edge handle addition & Section 3–4 main genus formulas** (`GaleaGauci-final-arxiv.tex`,
  `\label{additionalQuadFaces}` L240–246): witnessed
  by `nonvacuity_additionalQuadFaces` and `nonvacuity_mainGenusFormulas`.

## Formalization Notes

Documents the three compiled-source statement discrepancies in `arXiv:2405.05368v2` (L218–221
`\reppath{j}` vs. $\Box_{\alpha=1}^j P_{m_\alpha}$, L223 $(j - 4)$ vs. $(jr - 4)$, and L234–236
`\label{lem:WhitePartitionK2s2s}` universal vs. existential quadrilateral embedding of $K_{2r,2r}$),
while separating API hypothesis-sharpness witnesses (`Nonempty`, `Connected`, `Nonempty G.Dart`,
`1 ≤ r`, `2 ≤ s`) and joint-hypothesis non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2405_05368

open SimpleGraph Equiv Equiv.Perm

/-! ### 0. Shared Orbit Helpers for Finite Rotation Systems -/

section Helpers

private lemma isGraphRotation_of_fst_zpow {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hfst : ∀ d : G.Dart, (ρ d).fst = d.fst)
    (hsame : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂) :
    IsGraphRotation G ρ := by
  have hinv : ∀ d : G.Dart, (ρ⁻¹ d).fst = d.fst := fun d ↦ by
    have h := hfst (ρ⁻¹ d); simpa using h.symm
  have hzpow : ∀ (k : ℤ) (d : G.Dart), ((ρ ^ k) d).fst = d.fst := fun k d ↦
    Int.induction_on k rfl
      (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hfst, ih])
      (fun _ ih ↦ by
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih])
  refine fun d₁ d₂ ↦ ⟨?_, hsame d₁ d₂⟩
  rintro ⟨k, hk⟩; rw [← hk, hzpow]

private lemma mem_face_iff_period_four {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (d : G.Dart)
    (hper : (rotationFacePerm G ρ)^[4] d = d ∧ rotationFacePerm G ρ d ≠ d ∧
      (rotationFacePerm G ρ)^[2] d ≠ d ∧ (rotationFacePerm G ρ)^[3] d ≠ d) :
    ∀ x : G.Dart, rotationFaceOf G ρ x = rotationFaceOf G ρ d ↔
      x = d ∨ x = rotationFacePerm G ρ d ∨
        x = (rotationFacePerm G ρ)^[2] d ∨ x = (rotationFacePerm G ρ)^[3] d := by
  let φ := rotationFacePerm G ρ
  have h4 : φ^[4] d = d := hper.1
  have hinv : ∀ y ∈ ({d, φ d, φ^[2] d, φ^[3] d} : Set G.Dart),
      φ⁻¹ y ∈ ({d, φ d, φ^[2] d, φ^[3] d} : Set G.Dart) := by
    have hinvd : φ⁻¹ d = φ^[3] d := by
      apply φ.injective
      change φ (φ⁻¹ d) = φ^[4] d
      simp [h4]
    rintro y (hy | rfl | rfl | rfl)
    · rw [hy, hinvd]; exact Or.inr (Or.inr (Or.inr rfl))
    · simp
    · change φ⁻¹ (φ (φ d)) ∈ _; simp
    · change φ⁻¹ (φ (φ^[2] d)) ∈ _; simp
  have hzpow : ∀ z : ℤ, (φ ^ z) d = d ∨ (φ ^ z) d = φ d ∨
      (φ ^ z) d = φ^[2] d ∨ (φ ^ z) d = φ^[3] d := fun z ↦
    Int.induction_on z (Or.inl rfl)
      (fun _ ih ↦ by
        rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply]
        rcases ih with h | h | h | h <;> rw [h]
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl h4)
      (fun _ ih ↦ by
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hinv _ ih)
  intro x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := ((rotationFaceOf_eq_iff G ρ).mp hx).symm
    rw [← hz]; exact hzpow z
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · exact rotationFaceOf_facePerm G ρ d
    · exact (rotationFaceOf_facePerm G ρ (φ d)).trans (rotationFaceOf_facePerm G ρ d)
    · exact (rotationFaceOf_facePerm G ρ (φ^[2] d)).trans
        ((rotationFaceOf_facePerm G ρ (φ d)).trans (rotationFaceOf_facePerm G ρ d))

private lemma isQuadRotation_of_period_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hrot : IsGraphRotation G ρ)
    (hper : ∀ d : G.Dart, (rotationFacePerm G ρ)^[4] d = d ∧ rotationFacePerm G ρ d ≠ d ∧
      (rotationFacePerm G ρ)^[2] d ≠ d ∧ (rotationFacePerm G ρ)^[3] d ≠ d) :
    IsQuadRotation G ρ := by
  let φ := rotationFacePerm G ρ
  refine ⟨hrot, fun f ↦ ?_⟩
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective G ρ f
  rw [rotationFaceDegree_def, rotationFaceDarts_def]
  have hset : Finset.univ.filter (fun x : G.Dart ↦
      rotationFaceOf G ρ x = rotationFaceOf G ρ d) =
      ({d, φ d, φ^[2] d, φ^[3] d} : Finset G.Dart) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact mem_face_iff_period_four d (hper d) x
  rw [hset]
  have hp := hper d
  have h01 : d ≠ φ d := hp.2.1.symm
  have h02 : d ≠ φ^[2] d := hp.2.2.1.symm
  have h03 : d ≠ φ^[3] d := hp.2.2.2.symm
  have h12 : φ d ≠ φ^[2] d := fun h ↦ hp.2.1 (φ.injective h).symm
  have h13 : φ d ≠ φ^[3] d := fun h ↦ hp.2.2.1 (φ.injective h).symm
  have h23 : φ^[2] d ≠ φ^[3] d := fun h ↦ hp.2.1 (φ.injective (φ.injective h)).symm
  rw [Finset.card_insert_of_notMem (by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨h01, h02, h03⟩),
    Finset.card_insert_of_notMem (by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨h12, h13⟩),
    Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using h23),
    Finset.card_singleton]

end Helpers

/-! ### 1. Sharpness Witnesses for Bipartite Box Products and Quadrilateral Rotation Genus -/

section BasicSharpness

/-- Sharpness of the nonemptiness hypothesis `[Nonempty V]` in `isBipartite_boxProd_iff`
(reflecting the standing non-empty graph assumption for Cartesian product bipartiteness):
`(⊥ : SimpleGraph Empty) □ (⊤ : SimpleGraph (Fin 3))` is vacuously bipartite even though `K_3`
is not bipartite. -/
theorem sharpness_isBipartite_boxProd_empty :
    ((⊥ : SimpleGraph Empty) □ (⊤ : SimpleGraph (Fin 3))).IsBipartite ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  refine ⟨⟨Coloring.mk (fun x ↦ x.1.elim) (fun {x} ↦ x.1.elim)⟩, ?_⟩
  intro hbip
  have hcf := hbip.cliqueFree (by decide : 2 < 3)
  have hcl : (⊤ : SimpleGraph (Fin 3)).IsClique (Finset.univ : Finset (Fin 3)) := by
    intro a _ b _ hab; exact hab
  exact hcf (Finset.univ : Finset (Fin 3)) ⟨hcl, by simp⟩

private lemma cycle4_adj_add_two {u v : Fin 4} (h : (cycleGraph 4).Adj u v) :
    (cycleGraph 4).Adj u (v + 2) := by
  revert u v h; decide

private lemma cycle4_adj_cases {u v w : Fin 4}
    (h1 : (cycleGraph 4).Adj u v) (h2 : (cycleGraph 4).Adj u w) :
    w = v ∨ w = v + 2 := by
  revert u v w h1 h2; decide

/-- Explicit involutive rotation system on `C_4 ⊕g C_4` whose every face has degree `4`,
realizing a cellular quadrilateral embedding on two disjoint spheres. -/
def c4SumC4Rot : Perm ((cycleGraph 4 ⊕g cycleGraph 4)).Dart where
  toFun d :=
    match d with
    | ⟨(Sum.inl u, Sum.inl v), hadj⟩ =>
      ⟨(Sum.inl u, Sum.inl (v + 2)), by simpa using cycle4_adj_add_two (by simpa using hadj)⟩
    | ⟨(Sum.inr u, Sum.inr v), hadj⟩ =>
      ⟨(Sum.inr u, Sum.inr (v + 2)), by simpa using cycle4_adj_add_two (by simpa using hadj)⟩
    | ⟨(Sum.inl _, Sum.inr _), hadj⟩ => False.elim (by simp at hadj)
    | ⟨(Sum.inr _, Sum.inl _), hadj⟩ => False.elim (by simp at hadj)
  invFun d :=
    match d with
    | ⟨(Sum.inl u, Sum.inl v), hadj⟩ =>
      ⟨(Sum.inl u, Sum.inl (v + 2)), by simpa using cycle4_adj_add_two (by simpa using hadj)⟩
    | ⟨(Sum.inr u, Sum.inr v), hadj⟩ =>
      ⟨(Sum.inr u, Sum.inr (v + 2)), by simpa using cycle4_adj_add_two (by simpa using hadj)⟩
    | ⟨(Sum.inl _, Sum.inr _), hadj⟩ => False.elim (by simp at hadj)
    | ⟨(Sum.inr _, Sum.inl _), hadj⟩ => False.elim (by simp at hadj)
  left_inv d := by
    rcases d with ⟨⟨u | u, v | v⟩, hadj⟩
    · refine Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by fin_cases v <;> rfl)))
    · exact False.elim (by simp at hadj)
    · exact False.elim (by simp at hadj)
    · refine Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by fin_cases v <;> rfl)))
  right_inv d := by
    rcases d with ⟨⟨u | u, v | v⟩, hadj⟩
    · refine Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by fin_cases v <;> rfl)))
    · exact False.elim (by simp at hadj)
    · exact False.elim (by simp at hadj)
    · refine Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by fin_cases v <;> rfl)))

private lemma isQuadRotation_c4SumC4Rot :
    by classical exact IsQuadRotation (cycleGraph 4 ⊕g cycleGraph 4) c4SumC4Rot := by
  classical
  let G := cycleGraph 4 ⊕g cycleGraph 4
  have hrot : IsGraphRotation G c4SumC4Rot := isGraphRotation_of_fst_zpow
    (fun d ↦ by rcases d with ⟨⟨u | u, v | v⟩, hadj⟩ <;> simp [G] at hadj <;> rfl)
    (fun d₁ d₂ hfst ↦ by
      rcases d₁ with ⟨⟨u₁ | u₁, v₁ | v₁⟩, h1⟩ <;> rcases d₂ with ⟨⟨u₂ | u₂, v₂ | v₂⟩, h2⟩
      · obtain rfl : u₁ = u₂ := Sum.inl.inj hfst
        have h1' : (cycleGraph 4).Adj u₁ v₁ := by simpa [G] using h1
        have h2' : (cycleGraph 4).Adj u₁ v₂ := by simpa [G] using h2
        rcases cycle4_adj_cases h1' h2' with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, by rw [zpow_one]; rfl⟩
      · simp [G] at h2
      · simp [G] at h2
      · exact (Sum.inl_ne_inr hfst).elim
      · simp [G] at h1
      · simp [G] at h1
      · simp [G] at h1
      · simp [G] at h1
      · simp [G] at h1
      · simp [G] at h1
      · simp [G] at h1
      · simp [G] at h1
      · exact (Sum.inr_ne_inl hfst).elim
      · simp [G] at h2
      · simp [G] at h2
      · obtain rfl : u₁ = u₂ := Sum.inr.inj hfst
        have h1' : (cycleGraph 4).Adj u₁ v₁ := by simpa [G] using h1
        have h2' : (cycleGraph 4).Adj u₁ v₂ := by simpa [G] using h2
        rcases cycle4_adj_cases h1' h2' with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, by rw [zpow_one]; rfl⟩)
  refine isQuadRotation_of_period_four hrot fun d ↦ ?_
  let φ := rotationFacePerm G c4SumC4Rot
  have hper_inl : ∀ u : Fin 4,
      let x1 : G.Dart := ⟨(Sum.inl u, Sum.inl (u + 1)), by simp [G, cycleGraph_adj]⟩
      let x2 : G.Dart := ⟨(Sum.inl u, Sum.inl (u - 1)), by simp [G, cycleGraph_adj]⟩
      ((φ^[4] x1).toProd = x1.toProd ∧ (φ x1).toProd ≠ x1.toProd ∧
        (φ^[2] x1).toProd ≠ x1.toProd ∧ (φ^[3] x1).toProd ≠ x1.toProd) ∧
      ((φ^[4] x2).toProd = x2.toProd ∧ (φ x2).toProd ≠ x2.toProd ∧
        (φ^[2] x2).toProd ≠ x2.toProd ∧ (φ^[3] x2).toProd ≠ x2.toProd) := by
    decide
  have hper_inr : ∀ u : Fin 4,
      let x1 : G.Dart := ⟨(Sum.inr u, Sum.inr (u + 1)), by simp [G, cycleGraph_adj]⟩
      let x2 : G.Dart := ⟨(Sum.inr u, Sum.inr (u - 1)), by simp [G, cycleGraph_adj]⟩
      ((φ^[4] x1).toProd = x1.toProd ∧ (φ x1).toProd ≠ x1.toProd ∧
        (φ^[2] x1).toProd ≠ x1.toProd ∧ (φ^[3] x1).toProd ≠ x1.toProd) ∧
      ((φ^[4] x2).toProd = x2.toProd ∧ (φ x2).toProd ≠ x2.toProd ∧
        (φ^[2] x2).toProd ≠ x2.toProd ∧ (φ^[3] x2).toProd ≠ x2.toProd) := by
    decide
  have hcycle4_adj_dichotomy : ∀ u v : Fin 4, (cycleGraph 4).Adj u v → v = u + 1 ∨ v = u - 1 := by
    decide
  rcases d with ⟨⟨u | u, v | v⟩, h⟩
  · rcases hcycle4_adj_dichotomy u v (by simpa [G] using h) with rfl | rfl
    · have hp := (hper_inl u).1
      exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
        fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
    · have hp := (hper_inl u).2
      exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
        fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
  · exact False.elim (by simp at h)
  · exact False.elim (by simp at h)
  · rcases hcycle4_adj_dichotomy u v (by simpa [G] using h) with rfl | rfl
    · have hp := (hper_inr u).1
      exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
        fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
    · have hp := (hper_inr u).2
      exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
        fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩

/-- Sharpness of the connectedness hypothesis `G.Connected` in
`graphGenus_eq_of_isQuadRotation`: the disconnected graph `C_4 ⊕g C_4` is bipartite with `8`
vertices and `8` edges and admits a quadrilateral rotation system (`c4SumC4Rot`) embedding on two
disjoint spheres rather than a single connected surface, so it has orientable genus `0` whereas
`1 + 8 / 4 - 8 / 2 = -1`. -/
theorem sharpness_isQuadRotation_disconnected :
    (cycleGraph 4 ⊕g cycleGraph 4).IsBipartite ∧
      (by classical exact IsQuadRotation (cycleGraph 4 ⊕g cycleGraph 4) c4SumC4Rot) ∧
      Fintype.card (Fin 4 ⊕ Fin 4) = 8 ∧
      (by classical exact (cycleGraph 4 ⊕g cycleGraph 4).edgeFinset.card) = 8 ∧
      (cycleGraph 4 ⊕g cycleGraph 4).graphGenus = 0 ∧
      ((cycleGraph 4 ⊕g cycleGraph 4).graphGenus : ℚ) ≠ 1 + (8 : ℚ) / 4 - (8 : ℚ) / 2 := by
  classical
  have hbip : (cycleGraph 4 ⊕g cycleGraph 4).IsBipartite := by
    obtain ⟨c⟩ := isBipartite_cycleGraph_even 2
    refine ⟨Coloring.mk (Sum.elim c c) ?_⟩
    rintro (u | u) (v | v) hadj
    · exact c.valid (by simpa using hadj)
    · exact False.elim (by simp at hadj)
    · exact False.elim (by simp at hadj)
    · exact c.valid (by simpa using hadj)
  have hE : (cycleGraph 4 ⊕g cycleGraph 4).edgeFinset.card = 8 := by
    have hsum := (cycleGraph 4 ⊕g cycleGraph 4).sum_degrees_eq_twice_card_edges
    have hdegL : ∀ u : Fin 4, (cycleGraph 4 ⊕g cycleGraph 4).degree (Sum.inl u) = 2 := fun u ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hs : (cycleGraph 4 ⊕g cycleGraph 4).neighborFinset (Sum.inl u) =
          Finset.image Sum.inl ((cycleGraph 4).neighborFinset u) := by
        ext (x | x) <;> simp
      rw [hs, Finset.card_image_of_injective _ Sum.inl_injective, card_neighborFinset_eq_degree]
      exact cycleGraph_degree_three_le
    have hdegR : ∀ u : Fin 4, (cycleGraph 4 ⊕g cycleGraph 4).degree (Sum.inr u) = 2 := fun u ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hs : (cycleGraph 4 ⊕g cycleGraph 4).neighborFinset (Sum.inr u) =
          Finset.image Sum.inr ((cycleGraph 4).neighborFinset u) := by
        ext (x | x) <;> simp
      rw [hs, Finset.card_image_of_injective _ Sum.inr_injective, card_neighborFinset_eq_degree]
      exact cycleGraph_degree_three_le
    have hsumL : ∑ u : Fin 4, (cycleGraph 4 ⊕g cycleGraph 4).degree (Sum.inl u) = 8 := by
      simp_rw [hdegL]; decide
    have hsumR : ∑ u : Fin 4, (cycleGraph 4 ⊕g cycleGraph 4).degree (Sum.inr u) = 8 := by
      simp_rw [hdegR]; decide
    rw [Fintype.sum_sum_type] at hsum
    have hsum' : (∑ u : Fin 4, (cycleGraph 4 ⊕g cycleGraph 4).degree (Sum.inl u)) +
        (∑ u : Fin 4, (cycleGraph 4 ⊕g cycleGraph 4).degree (Sum.inr u)) =
        2 * (cycleGraph 4 ⊕g cycleGraph 4).edgeFinset.card := by
      convert hsum
    rw [hsumL, hsumR] at hsum'
    omega
  have hgen : (cycleGraph 4 ⊕g cycleGraph 4).graphGenus = 0 := by
    rw [graphGenus_sum, graphGenus_cycleGraph]
  refine ⟨hbip, isQuadRotation_c4SumC4Rot, by decide, hE, hgen, ?_⟩
  rw [hgen]; norm_num

/-- Sharpness of the nonempty-dart hypothesis `Nonempty G.Dart` in
`graphGenus_eq_of_isQuadRotation`: the single-vertex edgeless graph
`(⊥ : SimpleGraph (Fin 1))` is connected and bipartite with `1` vertex, `0` edges, and orientable
genus `0`, whereas `1 + 0 / 4 - 1 / 2 = 1 / 2`. -/
theorem sharpness_isQuadRotation_edgeless :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (⊥ : SimpleGraph (Fin 1)).IsBipartite ∧
      (⊥ : SimpleGraph (Fin 1)).graphGenus = 0 ∧
      ((⊥ : SimpleGraph (Fin 1)).graphGenus : ℚ) ≠ 1 + (0 : ℚ) / 4 - (1 : ℚ) / 2 := by
  refine ⟨⟨fun u v ↦ by fin_cases u; fin_cases v; rfl⟩, IsBipartite.bot _, graphGenus_bot, ?_⟩
  rw [graphGenus_bot]; norm_num

end BasicSharpness

/-! ### 2. Statement Discrepancies and Order-Bound Sharpness for Repeated Paths and Cubes -/

section WhiteDiscrepancies

/-- Discrepancy witness for the repeated-path orientable genus formula when stated for
`repEvenPath` ($\Box_{\alpha=1}^j P_{2m_\alpha}$) in place of `repPath`
($\Box_{\alpha=1}^j P_{m_\alpha}$) with even path orders: at `j = 3` and `m = (2, 2, 2)`,
`repEvenPath 3 m` ($P_4 \square P_4 \square P_4$) has `graphGenus ≥ 5`, whereas
`1 + (1 / 4) * (∏ α, 2) * (3 - 2 - ∑ α, 1 / 2) = 0`. -/
theorem erratum_whiteProp_repEvenPath :
    (∀ α : Fin 3, Even ((fun _ : Fin 3 ↦ 2) α)) ∧
      5 ≤ (repEvenPath 3 (fun _ : Fin 3 ↦ 2)).graphGenus ∧
      (1 : ℚ) + (1 / 4 : ℚ) * (∏ _α : Fin 3, (2 : ℚ)) *
          ((3 : ℚ) - 2 - ∑ _α : Fin 3, (1 : ℚ) / (2 : ℚ)) = 0 := by
  classical
  let m : Fin 3 → ℕ := fun _ ↦ 2
  have hbip : (repEvenPath 3 m).IsBipartite := isBipartite_repEvenPath 3 m
  have hV : Fintype.card (∀ α : Fin 3, Fin (2 * m α)) = 64 := by
    rw [card_vert_repEvenPath]; norm_num [m]
  have hE_q : ((repEvenPath 3 m).edgeFinset.card : ℚ) = 144 := by
    rw [card_edgeFinset_repEvenPath_rat 3 m (fun _ ↦ by norm_num [m])]
    norm_num [m]
  have hE : (repEvenPath 3 m).edgeFinset.card = 144 := by exact_mod_cast hE_q
  have hlow := card_edgeFinset_add_four_le_of_isBipartite_of_graphGenus (repEvenPath 3 m) hbip
    (by rw [hV]; omega)
  rw [hE, hV] at hlow
  refine ⟨fun _ ↦ even_two, by change 5 ≤ (repEvenPath 3 m).graphGenus; omega, ?_⟩
  norm_num

/-- Discrepancy witness for the repeated complete-bipartite orientable genus formula when the
factor `(j * r - 4)` is written without `r` as `(j - 4)`: at `r = 2` and `j = 2`,
`repCube 2 2` ($K_{2,2} \square K_{2,2}$) satisfies `1 ≤ (repCube 2 2).graphGenus`, whereas
`1 + 2 ^ (2 - 3) * 2 ^ 2 * (2 - 4) = -3`. -/
theorem erratum_whiteProp_repCube_missing_r :
    Even 2 ∧ 2 ≤ 2 ∧
      1 ≤ (repCube 2 2).graphGenus ∧
      (1 : ℚ) + (2 : ℚ) ^ ((2 : ℤ) - 3) * (2 : ℚ) ^ 2 * ((2 : ℚ) - 4) = -3 := by
  classical
  have hbip : (repCube 2 (2 : ℕ)).IsBipartite := isBipartite_repCube 2 2
  have hV : Fintype.card (Fin 2 → Fin 2 ⊕ Fin 2) = 16 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, card_vert_repCube]; norm_num
  have hE : (repCube 2 2).edgeFinset.card = 32 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, card_edgeFinset_repCube]; norm_num
  have hlow := card_edgeFinset_add_four_le_of_isBipartite_of_graphGenus (repCube 2 2) hbip
    (by rw [hV]; omega)
  rw [hE, hV] at hlow
  refine ⟨even_two, le_rfl, by omega, ?_⟩
  norm_num

/-- Discrepancy witness on $K_{4,4}$ (`r = 4`, `j = 1`) for the repeated complete-bipartite
orientable genus formula when `(j * r - 4)` is written as `(j - 4)`: `(repCube 1 4).graphGenus`
equals `1`, whereas `1 + 2 ^ (1 - 3) * 4 ^ 1 * (1 - 4) = -2`. -/
theorem erratum_whiteProp_repCube_K44 :
    Even 4 ∧ 1 ≤ 1 ∧
      (repCube 1 4).graphGenus = 1 ∧
      (1 : ℚ) + (2 : ℚ) ^ ((1 : ℤ) - 3) * (4 : ℚ) ^ 1 * ((1 : ℚ) - 4) = -2 := by
  have hiso : repCube 1 4 ≃g completeBipartiteGraph (Fin 4) (Fin 4) :=
    boxPowerOneIso (completeBipartiteGraph (Fin 4) (Fin 4))
  have hgen : (repCube 1 4).graphGenus = 1 := by
    rw [hiso.graphGenus_eq, graphGenus_completeBipartiteGraph_fin_four]
  refine ⟨by decide, le_rfl, hgen, ?_⟩
  norm_num

/-- Sharpness of the positive-order hypothesis `1 ≤ r` in the orientable genus formula for
`repCube j r` ($\Box_{\alpha=1}^j K_{r,r}$) with `r` even: at `r = 0` and `j = 1`, `repCube 1 0` is
empty and has `graphGenus = 0`, whereas `1 + 2 ^ (1 - 3) * 0 ^ 1 * (1 * 0 - 4) = 1`. -/
theorem sharpness_repCube_r_zero :
    Even 0 ∧ 1 ≤ 1 ∧
      (repCube 1 0).graphGenus = 0 ∧
      (1 : ℚ) + (2 : ℚ) ^ ((1 : ℤ) - 3) * (0 : ℚ) ^ 1 * ((1 : ℚ) * 0 - 4) = 1 := by
  have hbot : repCube 1 0 = ⊥ := by
    ext x y
    simp only [repCube_adj, bot_adj, completeBipartiteGraph_adj, iff_false]
    rintro ⟨α, (⟨h, _⟩ | ⟨h, _⟩), -⟩
    · rcases hx : x α with i | i
      · exact i.elim0
      · simp [hx] at h
    · rcases hx : x α with i | i
      · simp [hx] at h
      · exact i.elim0
  refine ⟨⟨0, rfl⟩, le_rfl, ?_, ?_⟩
  · rw [hbot]; exact graphGenus_bot
  · norm_num

end WhiteDiscrepancies

/-! ### 3. Discrepancy Witness for Universal Quadrilateral Face Partitions on $K_{4,4}$ -/

section BadK44Partition

private def badLNext : Fin 4 → Fin 4 → Fin 4
  | 0, x => x + 1
  | 1, 0 => 1
  | 1, 1 => 3
  | 1, 2 => 0
  | 1, 3 => 2
  | 2, 0 => 2
  | 2, 1 => 0
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, x => x - 1

private def badLPrev : Fin 4 → Fin 4 → Fin 4
  | 0, x => x - 1
  | 1, 0 => 2
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 1
  | 2, 0 => 1
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 2
  | 3, x => x + 1

private def badRNext : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 3
  | 0, 1 => 2
  | 0, 2 => 0
  | 0, 3 => 1
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 1
  | 1, 3 => 0
  | 2, x => x - 1
  | 3, x => x + 1

private def badRPrev : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 2
  | 0, 1 => 3
  | 0, 2 => 1
  | 0, 3 => 0
  | 1, 0 => 3
  | 1, 1 => 2
  | 1, 2 => 0
  | 1, 3 => 1
  | 2, x => x + 1
  | 3, x => x - 1

/-- Explicit quadrilateral rotation system on `K_{4,4}` (`completeBipartiteGraph (Fin 4) (Fin 4)`)
in which no two faces are vertex-disjoint. -/
def badK44Rot : Perm (completeBipartiteGraph (Fin 4) (Fin 4)).Dart where
  toFun d :=
    match d with
    | ⟨(Sum.inl i, Sum.inr j), _⟩ => ⟨(Sum.inl i, Sum.inr (badLNext i j)), by simp⟩
    | ⟨(Sum.inr j, Sum.inl i), _⟩ => ⟨(Sum.inr j, Sum.inl (badRNext j i)), by simp⟩
    | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp at h)
    | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp at h)
  invFun d :=
    match d with
    | ⟨(Sum.inl i, Sum.inr j), _⟩ => ⟨(Sum.inl i, Sum.inr (badLPrev i j)), by simp⟩
    | ⟨(Sum.inr j, Sum.inl i), _⟩ => ⟨(Sum.inr j, Sum.inl (badRPrev j i)), by simp⟩
    | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp at h)
    | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp at h)
  left_inv d := by
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp at hadj
    · have h : ∀ a b : Fin 4, badLPrev a (badLNext a b) = b := by decide
      exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (h i j')))
    · have h : ∀ a b : Fin 4, badRPrev a (badRNext a b) = b := by decide
      exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (h j i')))
  right_inv d := by
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp at hadj
    · have h : ∀ a b : Fin 4, badLNext a (badLPrev a b) = b := by decide
      exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (h i j')))
    · have h : ∀ a b : Fin 4, badRNext a (badRPrev a b) = b := by decide
      exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (h j i')))

private def badK44Reps : Fin 8 → (completeBipartiteGraph (Fin 4) (Fin 4)).Dart
  | 0 => ⟨(Sum.inl 0, Sum.inr 0), by simp⟩
  | 1 => ⟨(Sum.inl 0, Sum.inr 1), by simp⟩
  | 2 => ⟨(Sum.inl 0, Sum.inr 2), by simp⟩
  | 3 => ⟨(Sum.inl 0, Sum.inr 3), by simp⟩
  | 4 => ⟨(Sum.inl 1, Sum.inr 0), by simp⟩
  | 5 => ⟨(Sum.inl 1, Sum.inr 1), by simp⟩
  | 6 => ⟨(Sum.inl 1, Sum.inr 2), by simp⟩
  | 7 => ⟨(Sum.inl 2, Sum.inr 2), by simp⟩

/-- Discrepancy witness for universal face-partitionability over all quadrilateral embeddings of
$K_{2r,2r}$ at `r = 2`: `badK44Rot` is a quadrilateral rotation system on $K_{4,4}$ with `8` faces
in which every pair of faces shares at least one vertex, so no partition of its faces into `4`
subsets of `2` mutually vertex-disjoint faces exists. -/
theorem erratum_whitePartition_universal_K44 :
    let K := completeBipartiteGraph (Fin 4) (Fin 4)
    (by classical exact IsQuadRotation K badK44Rot) ∧
      (by classical exact Fintype.card (RotationFace K badK44Rot)) = 8 ∧
      ∀ f₁ f₂ : RotationFace K badK44Rot,
        ∃ v : Fin 4 ⊕ Fin 4,
          (∃ d₁ : K.Dart, rotationFaceOf K badK44Rot d₁ = f₁ ∧ d₁.fst = v) ∧
          (∃ d₂ : K.Dart, rotationFaceOf K badK44Rot d₂ = f₂ ∧ d₂.fst = v) := by
  classical
  let K := completeBipartiteGraph (Fin 4) (Fin 4)
  let φ := rotationFacePerm K badK44Rot
  have hrotL : ∀ i b₁ b₂ : Fin 4,
      ∃ t : Fin 4, ((badK44Rot ^ t.val) ⟨(Sum.inl i, Sum.inr b₁), by simp⟩).toProd =
        (Sum.inl i, Sum.inr b₂) := by
    decide
  have hrotR : ∀ j a₁ a₂ : Fin 4,
      ∃ t : Fin 4, ((badK44Rot ^ t.val) ⟨(Sum.inr j, Sum.inl a₁), by simp⟩).toProd =
        (Sum.inr j, Sum.inl a₂) := by
    decide
  have hrot : IsGraphRotation K badK44Rot := isGraphRotation_of_fst_zpow
    (fun d ↦ by rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp [K] at hadj <;> rfl)
    (fun d₁ d₂ hfst ↦ by
      rcases d₁ with ⟨⟨i₁ | j₁, a₁ | b₁⟩, h1⟩ <;> rcases d₂ with ⟨⟨i₂ | j₂, a₂ | b₂⟩, h2⟩ <;>
        simp [K] at h1 h2
      · obtain rfl : i₁ = i₂ := Sum.inl.inj hfst
        obtain ⟨t, ht⟩ := hrotL i₁ b₁ b₂
        exact ⟨t.val, by simpa using Dart.ext _ _ ht⟩
      · exact (Sum.inl_ne_inr hfst).elim
      · exact (Sum.inr_ne_inl hfst).elim
      · obtain rfl : j₁ = j₂ := Sum.inr.inj hfst
        obtain ⟨t, ht⟩ := hrotR j₁ a₁ a₂
        exact ⟨t.val, by simpa using Dart.ext _ _ ht⟩)
  have hperL : ∀ i j : Fin 4,
      let x : K.Dart := ⟨(Sum.inl i, Sum.inr j), by simp [K]⟩
      (φ^[4] x).toProd = x.toProd ∧ (φ x).toProd ≠ x.toProd ∧
        (φ^[2] x).toProd ≠ x.toProd ∧ (φ^[3] x).toProd ≠ x.toProd := by
    decide
  have hperR : ∀ j i : Fin 4,
      let x : K.Dart := ⟨(Sum.inr j, Sum.inl i), by simp [K]⟩
      (φ^[4] x).toProd = x.toProd ∧ (φ x).toProd ≠ x.toProd ∧
        (φ^[2] x).toProd ≠ x.toProd ∧ (φ^[3] x).toProd ≠ x.toProd := by
    decide
  have hper : ∀ d : K.Dart,
      φ^[4] d = d ∧ φ d ≠ d ∧ φ^[2] d ≠ d ∧ φ^[3] d ≠ d := fun d ↦ by
    rcases d with ⟨⟨i | j, i' | j'⟩, h⟩ <;> simp [K] at h
    · have hp := hperL i j'
      exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
        fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
    · have hp := hperR j i'
      exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
        fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
  have hquad : IsQuadRotation K badK44Rot := isQuadRotation_of_period_four hrot hper
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  have hE : K.edgeFinset.card = 16 := by rw [card_edgeFinset_completeBipartiteGraph]
  have hF : Fintype.card (RotationFace K badK44Rot) = 8 := by omega
  have hcovL : ∀ i j : Fin 4,
      ∃ k : Fin 8, ∃ t : Fin 4, (φ^[t.val] (badK44Reps k)).toProd = (Sum.inl i, Sum.inr j) := by
    decide
  have hcovR : ∀ j i : Fin 4,
      ∃ k : Fin 8, ∃ t : Fin 4, (φ^[t.val] (badK44Reps k)).toProd = (Sum.inr j, Sum.inl i) := by
    decide
  have hcov : ∀ d : K.Dart, ∃ k : Fin 8, ∃ t : Fin 4, φ^[t.val] (badK44Reps k) = d := fun d ↦ by
    rcases d with ⟨⟨i | j, i' | j'⟩, h⟩ <;> simp [K] at h
    · obtain ⟨k, t, ht⟩ := hcovL i j'
      exact ⟨k, t, Dart.ext _ _ ht⟩
    · obtain ⟨k, t, ht⟩ := hcovR j i'
      exact ⟨k, t, Dart.ext _ _ ht⟩
  have hshare : ∀ k₁ k₂ : Fin 8, ∃ t₁ t₂ : Fin 4,
      (φ^[t₁.val] (badK44Reps k₁)).fst = (φ^[t₂.val] (badK44Reps k₂)).fst := by
    decide
  refine ⟨hquad, hF, fun f₁ f₂ ↦ ?_⟩
  obtain ⟨d₁, rfl⟩ := rotationFaceOf_surjective K badK44Rot f₁
  obtain ⟨d₂, rfl⟩ := rotationFaceOf_surjective K badK44Rot f₂
  obtain ⟨k₁, t₁, ht₁⟩ := hcov d₁
  obtain ⟨k₂, t₂, ht₂⟩ := hcov d₂
  obtain ⟨s₁, s₂, hs⟩ := hshare k₁ k₂
  have hmem : ∀ (k : Fin 8) (t : Fin 4),
      rotationFaceOf K badK44Rot (φ^[t.val] (badK44Reps k)) =
        rotationFaceOf K badK44Rot (badK44Reps k) := fun k t ↦ by
    rw [mem_face_iff_period_four _ (hper _)]
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hf1 : rotationFaceOf K badK44Rot (φ^[s₁.val] (badK44Reps k₁)) =
      rotationFaceOf K badK44Rot d₁ := by
    rw [← ht₁, hmem k₁ s₁, hmem k₁ t₁]
  have hf2 : rotationFaceOf K badK44Rot (φ^[s₂.val] (badK44Reps k₂)) =
      rotationFaceOf K badK44Rot d₂ := by
    rw [← ht₂, hmem k₂ s₂, hmem k₂ t₂]
  exact ⟨(φ^[s₁.val] (badK44Reps k₁)).fst,
    ⟨φ^[s₁.val] (badK44Reps k₁), hf1, rfl⟩,
    ⟨φ^[s₂.val] (badK44Reps k₂), hf2, hs.symm⟩⟩

end BadK44Partition

/-! ### 4. Cycle-Length Sharpness at $s = 1$ for `repCube 1 2 □ cycleGraph 2` -/

section CubePathSEqOne

private def k22CW : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
  | Sum.inl i => Sum.inr i
  | Sum.inr j => Sum.inl (j + 1)

private def k22CCW : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
  | Sum.inl i => Sum.inr (i + 1)
  | Sum.inr j => Sum.inl j

private lemma k22_adj_cw (u : Fin 2 ⊕ Fin 2) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u (k22CW u) := by
  rcases u with i | j <;> simp [k22CW]

private lemma k22_adj_ccw (u : Fin 2 ⊕ Fin 2) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u (k22CCW u) := by
  rcases u with i | j <;> simp [k22CCW]

private lemma cycle2_adj_01 : (cycleGraph 2).Adj (0 : Fin 2) 1 :=
  cycleGraph_adj.mpr (Or.inl rfl)

private lemma cycle2_adj_10 : (cycleGraph 2).Adj (1 : Fin 2) 0 :=
  cycle2_adj_01.symm

private def q3Next :
    (completeBipartiteGraph (Fin 2) (Fin 2) □ cycleGraph 2).Dart →
      (completeBipartiteGraph (Fin 2) (Fin 2) □ cycleGraph 2).Dart
  | ⟨((u, 0), (v, 0)), _⟩ =>
    if v = k22CW u then ⟨((u, 0), (k22CCW u, 0)), boxProd_adj.mpr (.inl ⟨k22_adj_ccw u, rfl⟩)⟩
    else ⟨((u, 0), (u, 1)), boxProd_adj.mpr (.inr ⟨cycle2_adj_01, rfl⟩)⟩
  | ⟨((u, 0), (_, 1)), _⟩ =>
    ⟨((u, 0), (k22CW u, 0)), boxProd_adj.mpr (.inl ⟨k22_adj_cw u, rfl⟩)⟩
  | ⟨((u, 1), (v, 1)), _⟩ =>
    if v = k22CCW u then ⟨((u, 1), (k22CW u, 1)), boxProd_adj.mpr (.inl ⟨k22_adj_cw u, rfl⟩)⟩
    else ⟨((u, 1), (u, 0)), boxProd_adj.mpr (.inr ⟨cycle2_adj_10, rfl⟩)⟩
  | ⟨((u, 1), (_, 0)), _⟩ =>
    ⟨((u, 1), (k22CCW u, 1)), boxProd_adj.mpr (.inl ⟨k22_adj_ccw u, rfl⟩)⟩

private def q3Prev :
    (completeBipartiteGraph (Fin 2) (Fin 2) □ cycleGraph 2).Dart →
      (completeBipartiteGraph (Fin 2) (Fin 2) □ cycleGraph 2).Dart
  | ⟨((u, 0), (v, 0)), _⟩ =>
    if v = k22CW u then ⟨((u, 0), (u, 1)), boxProd_adj.mpr (.inr ⟨cycle2_adj_01, rfl⟩)⟩
    else ⟨((u, 0), (k22CW u, 0)), boxProd_adj.mpr (.inl ⟨k22_adj_cw u, rfl⟩)⟩
  | ⟨((u, 0), (_, 1)), _⟩ =>
    ⟨((u, 0), (k22CCW u, 0)), boxProd_adj.mpr (.inl ⟨k22_adj_ccw u, rfl⟩)⟩
  | ⟨((u, 1), (v, 1)), _⟩ =>
    if v = k22CCW u then ⟨((u, 1), (u, 0)), boxProd_adj.mpr (.inr ⟨cycle2_adj_10, rfl⟩)⟩
    else ⟨((u, 1), (k22CCW u, 1)), boxProd_adj.mpr (.inl ⟨k22_adj_ccw u, rfl⟩)⟩
  | ⟨((u, 1), (_, 0)), _⟩ =>
    ⟨((u, 1), (k22CW u, 1)), boxProd_adj.mpr (.inl ⟨k22_adj_cw u, rfl⟩)⟩

private lemma k22_cw_ne_ccw (u : Fin 2 ⊕ Fin 2) : k22CW u ≠ k22CCW u := by
  rcases u with i | j <;> [fin_cases i; fin_cases j] <;> decide

private lemma k22_adj_dichotomy (u v : Fin 2 ⊕ Fin 2)
    (h : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u v) :
    v = k22CW u ∨ v = k22CCW u := by
  rcases u with i | j <;> rcases v with i' | j'
  · simp at h
  · fin_cases i <;> fin_cases j' <;> simp [k22CW, k22CCW]
  · fin_cases j <;> fin_cases i' <;> simp [k22CW, k22CCW]
  · simp at h

private def q3Rot :
    Perm (completeBipartiteGraph (Fin 2) (Fin 2) □ cycleGraph 2).Dart where
  toFun := q3Next
  invFun := q3Prev
  left_inv d := by
    rcases d with ⟨⟨⟨u, b⟩, ⟨v, c⟩⟩, h⟩
    dsimp only at h
    have hadj := boxProd_adj.mp h
    fin_cases b <;> fin_cases c
    · rcases hadj with ⟨huv, -⟩ | ⟨hc, -⟩
      · rcases k22_adj_dichotomy u v huv with rfl | rfl
        · simp [q3Next, q3Prev, (k22_cw_ne_ccw u).symm]
        · simp [q3Next, q3Prev, (k22_cw_ne_ccw u).symm]
      · exact False.elim (hc.ne rfl)
    · rcases hadj with ⟨-, h01⟩ | ⟨-, huv⟩
      · simp at h01
      · subst huv; simp [q3Next, q3Prev]
    · rcases hadj with ⟨-, h10⟩ | ⟨-, huv⟩
      · simp at h10
      · subst huv; simp [q3Next, q3Prev]
    · rcases hadj with ⟨huv, -⟩ | ⟨hc, -⟩
      · rcases k22_adj_dichotomy u v huv with rfl | rfl
        · simp [q3Next, q3Prev, k22_cw_ne_ccw u]
        · simp [q3Next, q3Prev, k22_cw_ne_ccw u]
      · exact False.elim (hc.ne rfl)
  right_inv d := by
    rcases d with ⟨⟨⟨u, b⟩, ⟨v, c⟩⟩, h⟩
    dsimp only at h
    have hadj := boxProd_adj.mp h
    fin_cases b <;> fin_cases c
    · rcases hadj with ⟨huv, -⟩ | ⟨hc, -⟩
      · rcases k22_adj_dichotomy u v huv with rfl | rfl
        · simp [q3Next, q3Prev]
        · simp [q3Next, q3Prev, (k22_cw_ne_ccw u).symm]
      · exact False.elim (hc.ne rfl)
    · rcases hadj with ⟨-, h01⟩ | ⟨-, huv⟩
      · simp at h01
      · subst huv; simp [q3Next, q3Prev, (k22_cw_ne_ccw u).symm]
    · rcases hadj with ⟨-, h10⟩ | ⟨-, huv⟩
      · simp at h10
      · subst huv; simp [q3Next, q3Prev, k22_cw_ne_ccw u]
    · rcases hadj with ⟨huv, -⟩ | ⟨hc, -⟩
      · rcases k22_adj_dichotomy u v huv with rfl | rfl
        · simp [q3Next, q3Prev, k22_cw_ne_ccw u]
        · simp [q3Next, q3Prev]
      · exact False.elim (hc.ne rfl)

/-- Sharpness of the cycle-length hypothesis `2 ≤ s` for the orientable genus formula of
`repCube i (2 * r) □ cycleGraph (2 * s)` at `i = 1`, `r = 1`, `s = 1`: `cycleGraph 2` is
isomorphic to `pathGraph 2` and has `1` edge (rather than `2 * s = 2` edges), and
`repCube 1 2 □ cycleGraph 2` has orientable genus `0`, whereas
`1 + 2 ^ (2 * 1 - 1) * 1 * 1 ^ 1 * (1 * 1 - 1) = 1`. -/
theorem sharpness_cubeCycle_s_eq_one :
    Nonempty (cycleGraph 2 ≃g pathGraph 2) ∧
      (cycleGraph 2).edgeFinset.card = 1 ∧
      (repCube 1 2 □ cycleGraph 2).graphGenus = 0 ∧
      (1 : ℤ) + 2 ^ (2 * 1 - 1) * 1 * 1 ^ 1 * (1 * 1 - 1) = 1 := by
  classical
  have hisoC : Nonempty (cycleGraph 2 ≃g pathGraph 2) :=
    ⟨{ toEquiv := Equiv.refl (Fin 2)
       map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }⟩
  have hE2 : (cycleGraph 2).edgeFinset.card = 1 := by decide
  let Q := completeBipartiteGraph (Fin 2) (Fin 2) □ cycleGraph 2
  have hrot : IsGraphRotation Q q3Rot := isGraphRotation_of_fst_zpow
    (fun d ↦ by
      rcases d with ⟨⟨⟨u, b⟩, ⟨v, c⟩⟩, h⟩
      fin_cases b <;> fin_cases c
      · by_cases hv : v = k22CW u <;> simp [q3Rot, q3Next, hv]
      · rfl
      · rfl
      · by_cases hv : v = k22CCW u <;> simp [q3Rot, q3Next, hv])
    (fun d₁ d₂ hfst ↦ by
      rcases d₁ with ⟨⟨⟨u₁, b₁⟩, ⟨v₁, c₁⟩⟩, h1⟩
      rcases d₂ with ⟨⟨⟨u₂, b₂⟩, ⟨v₂, c₂⟩⟩, h2⟩
      obtain ⟨rfl, rfl⟩ : u₁ = u₂ ∧ b₁ = b₂ := Prod.ext_iff.mp hfst
      have hreach0 : ∀ v c (hc : Q.Adj (u₁, 0) (v, c)), ∃ t : ℕ,
          (q3Rot ^ (t : ℤ)) ⟨((u₁, 0), (k22CW u₁, 0)),
              boxProd_adj.mpr (.inl ⟨k22_adj_cw u₁, rfl⟩)⟩ =
            ⟨((u₁, 0), (v, c)), hc⟩ := fun v c hc ↦ by
        rcases boxProd_adj.mp hc with ⟨huv, hc0⟩ | ⟨h0c, hvu⟩
        · obtain rfl : c = 0 := hc0.symm
          rcases k22_adj_dichotomy u₁ v huv with rfl | rfl
          · exact ⟨0, rfl⟩
          · refine ⟨1, ?_⟩
            rw [Nat.cast_one, zpow_one]
            simp [q3Rot, q3Next]
        · obtain rfl : u₁ = v := hvu
          have hc1 : c = 1 := by
            fin_cases c <;> first | exact False.elim (h0c.ne rfl) | rfl
          subst hc1
          refine ⟨2, ?_⟩
          rw [Nat.cast_ofNat, show (2 : ℤ) = 1 + 1 by rfl,
            zpow_add, zpow_one, Perm.mul_apply]
          simp [q3Rot, q3Next, (k22_cw_ne_ccw u₁).symm]
      have hreach1 : ∀ v c (hc : Q.Adj (u₁, 1) (v, c)), ∃ t : ℕ,
          (q3Rot ^ (t : ℤ)) ⟨((u₁, 1), (k22CCW u₁, 1)),
              boxProd_adj.mpr (.inl ⟨k22_adj_ccw u₁, rfl⟩)⟩ =
            ⟨((u₁, 1), (v, c)), hc⟩ := fun v c hc ↦ by
        rcases boxProd_adj.mp hc with ⟨huv, hc1⟩ | ⟨h1c, hvu⟩
        · obtain rfl : c = 1 := hc1.symm
          rcases k22_adj_dichotomy u₁ v huv with rfl | rfl
          · refine ⟨1, ?_⟩
            rw [Nat.cast_one, zpow_one]
            simp [q3Rot, q3Next]
          · exact ⟨0, rfl⟩
        · obtain rfl : u₁ = v := hvu
          have hc0 : c = 0 := by
            fin_cases c <;> first | rfl | exact False.elim (h1c.ne rfl)
          subst hc0
          refine ⟨2, ?_⟩
          rw [Nat.cast_ofNat, show (2 : ℤ) = 1 + 1 by rfl,
            zpow_add, zpow_one, Perm.mul_apply]
          simp [q3Rot, q3Next, k22_cw_ne_ccw u₁]
      fin_cases b₁
      · obtain ⟨t₁, ht₁⟩ := hreach0 v₁ c₁ h1
        obtain ⟨t₂, ht₂⟩ := hreach0 v₂ c₂ h2
        exact (Perm.SameCycle.symm ⟨t₁, ht₁⟩).trans ⟨t₂, ht₂⟩
      · obtain ⟨t₁, ht₁⟩ := hreach1 v₁ c₁ h1
        obtain ⟨t₂, ht₂⟩ := hreach1 v₂ c₂ h2
        exact (Perm.SameCycle.symm ⟨t₁, ht₁⟩).trans ⟨t₂, ht₂⟩)
  let φ := rotationFacePerm Q q3Rot
  have hperH_LR : ∀ (i j' b' : Fin 2),
      let x : Q.Dart := ⟨((Sum.inl i, b'), (Sum.inr j', b')),
        boxProd_adj.mpr (.inl ⟨by simp, rfl⟩)⟩
      (φ^[4] x).toProd = x.toProd ∧ (φ x).toProd ≠ x.toProd ∧
        (φ^[2] x).toProd ≠ x.toProd ∧ (φ^[3] x).toProd ≠ x.toProd := by
    decide
  have hperH_RL : ∀ (j i' b' : Fin 2),
      let x : Q.Dart := ⟨((Sum.inr j, b'), (Sum.inl i', b')),
        boxProd_adj.mpr (.inl ⟨by simp, rfl⟩)⟩
      (φ^[4] x).toProd = x.toProd ∧ (φ x).toProd ≠ x.toProd ∧
        (φ^[2] x).toProd ≠ x.toProd ∧ (φ^[3] x).toProd ≠ x.toProd := by
    decide
  have hperV_01 : ∀ (u : Fin 2 ⊕ Fin 2),
      let x : Q.Dart := ⟨((u, 0), (u, 1)), boxProd_adj.mpr (.inr ⟨cycle2_adj_01, rfl⟩)⟩
      (φ^[4] x).toProd = x.toProd ∧ (φ x).toProd ≠ x.toProd ∧
        (φ^[2] x).toProd ≠ x.toProd ∧ (φ^[3] x).toProd ≠ x.toProd := by
    decide
  have hperV_10 : ∀ (u : Fin 2 ⊕ Fin 2),
      let x : Q.Dart := ⟨((u, 1), (u, 0)), boxProd_adj.mpr (.inr ⟨cycle2_adj_10, rfl⟩)⟩
      (φ^[4] x).toProd = x.toProd ∧ (φ x).toProd ≠ x.toProd ∧
        (φ^[2] x).toProd ≠ x.toProd ∧ (φ^[3] x).toProd ≠ x.toProd := by
    decide
  have hper4 : ∀ d : Q.Dart, φ^[4] d = d ∧ φ d ≠ d ∧ φ^[2] d ≠ d ∧ φ^[3] d ≠ d := fun d ↦ by
    rcases d with ⟨⟨⟨u, b⟩, ⟨v, c⟩⟩, h⟩
    dsimp only at h
    rcases boxProd_adj.mp h with ⟨huv, rfl⟩ | ⟨hbc, rfl⟩
    · rcases u with i | j <;> rcases v with i' | j'
      · exact False.elim (by simp at huv)
      · have hp := hperH_LR i j' b
        exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
          fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
      · have hp := hperH_RL j i' b
        exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
          fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
      · exact False.elim (by simp at huv)
    · fin_cases b <;> fin_cases c
      · exact False.elim (hbc.ne rfl)
      · have hp := hperV_01 u
        exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
          fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
      · have hp := hperV_10 u
        exact ⟨Dart.ext _ _ hp.1, fun e ↦ hp.2.1 (congrArg Dart.toProd e),
          fun e ↦ hp.2.2.1 (congrArg Dart.toProd e), fun e ↦ hp.2.2.2 (congrArg Dart.toProd e)⟩
      · exact False.elim (hbc.ne rfl)
  have hquad : IsQuadRotation Q q3Rot := isQuadRotation_of_period_four hrot hper4
  have hconnQ : Q.Connected :=
    (connected_completeBipartiteGraph_fin (by decide) (by decide)).boxProd
      (connected_cycleGraph_add_one (n := 1))
  have hdQ : Nonempty Q.Dart :=
    ⟨⟨((Sum.inl 0, 0), (Sum.inl 0, 1)), boxProd_adj.mpr (.inr ⟨cycle2_adj_01, rfl⟩)⟩⟩
  have hbipQ : Q.IsBipartite := isBipartite_boxProd_iff.mpr
    ⟨IsBipartite.completeBipartiteGraph _ _, isBipartite_cycleGraph_even 1⟩
  have hgenQ := (graphGenus_eq_of_isQuadRotation hconnQ hdQ hbipQ hquad).1
  have hVQ : Fintype.card ((Fin 2 ⊕ Fin 2) × Fin 2) = 8 := by decide
  have hEQ : Q.edgeFinset.card = 12 := by
    rw [card_edgeFinset_boxProd, card_edgeFinset_completeBipartiteGraph, hE2]
    decide
  rw [hVQ, hEQ] at hgenQ
  have hQ0 : Q.graphGenus = 0 := by omega
  have hisoQ : repCube 1 2 □ cycleGraph 2 ≃g Q :=
    { toEquiv := Equiv.prodCongr (boxPowerOneIso (completeBipartiteGraph (Fin 2) (Fin 2))).toEquiv
        (Equiv.refl (Fin 2))
      map_rel_iff' := by
        rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
        have hx : x₁ 0 = x₂ 0 ↔ x₁ = x₂ :=
          ⟨fun h ↦ funext fun α ↦ Fin.fin_one_eq_zero α ▸ h, fun h ↦ congrFun h 0⟩
        simp [Q, boxProd_adj, hx] }
  refine ⟨hisoC, hE2, ?_, by norm_num⟩
  rw [hisoQ.graphGenus_eq, hQ0]

end CubePathSEqOne

/-! ### 5. Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Local decidable adjacency instance for `cycleGraph 4 □ pathGraph 3`. -/
@[instance_reducible]
local instance instDecidableRelPrismAdj : DecidableRel (cycleGraph 4 □ pathGraph 3).Adj := fun x y ↦
  decidable_of_iff
    ((cycleGraph 4).Adj x.1 y.1 ∧ x.2 = y.2 ∨ (pathGraph 3).Adj x.2 y.2 ∧ x.1 = y.1)
    boxProd_adj.symm

private def prismNextProd :
    (Fin 4 × Fin 3) × (Fin 4 × Fin 3) → (Fin 4 × Fin 3) × (Fin 4 × Fin 3)
  | ((u, 0), (v, 0)) => if v = u + 1 then ((u, 0), (u, 1)) else ((u, 0), (u + 1, 0))
  | ((u, 0), (_, _)) => ((u, 0), (u - 1, 0))
  | ((u, 1), (_, 0)) => ((u, 1), (u + 1, 1))
  | ((u, 1), (v, 1)) => if v = u + 1 then ((u, 1), (u, 2)) else ((u, 1), (u, 0))
  | ((u, 1), (_, 2)) => ((u, 1), (u - 1, 1))
  | ((u, 2), (_, 1)) => ((u, 2), (u + 1, 2))
  | ((u, 2), (v, 2)) => if v = u + 1 then ((u, 2), (u - 1, 2)) else ((u, 2), (u, 1))
  | ((u, 2), (_, 0)) => ((u, 2), (u + 1, 2))

private def prismPrevProd :
    (Fin 4 × Fin 3) × (Fin 4 × Fin 3) → (Fin 4 × Fin 3) × (Fin 4 × Fin 3)
  | ((u, 0), (v, 0)) => if v = u + 1 then ((u, 0), (u - 1, 0)) else ((u, 0), (u, 1))
  | ((u, 0), (_, _)) => ((u, 0), (u + 1, 0))
  | ((u, 1), (_, 0)) => ((u, 1), (u - 1, 1))
  | ((u, 1), (v, 1)) => if v = u + 1 then ((u, 1), (u, 0)) else ((u, 1), (u, 2))
  | ((u, 1), (_, 2)) => ((u, 1), (u + 1, 1))
  | ((u, 2), (_, 1)) => ((u, 2), (u - 1, 2))
  | ((u, 2), (v, 2)) => if v = u + 1 then ((u, 2), (u, 1)) else ((u, 2), (u + 1, 2))
  | ((u, 2), (_, 0)) => ((u, 2), (u - 1, 2))

private def prismFaceProd
    (p : (Fin 4 × Fin 3) × (Fin 4 × Fin 3)) : (Fin 4 × Fin 3) × (Fin 4 × Fin 3) :=
  prismPrevProd (p.2, p.1)

private lemma prismNextProd_adj :
    ∀ (u₁ u₂ : Fin 4) (w₁ w₂ : Fin 3),
      (cycleGraph 4 □ pathGraph 3).Adj (u₁, w₁) (u₂, w₂) →
        (cycleGraph 4 □ pathGraph 3).Adj
          (prismNextProd ((u₁, w₁), (u₂, w₂))).1 (prismNextProd ((u₁, w₁), (u₂, w₂))).2 := by
  decide

private lemma prismPrevProd_adj :
    ∀ (u₁ u₂ : Fin 4) (w₁ w₂ : Fin 3),
      (cycleGraph 4 □ pathGraph 3).Adj (u₁, w₁) (u₂, w₂) →
        (cycleGraph 4 □ pathGraph 3).Adj
          (prismPrevProd ((u₁, w₁), (u₂, w₂))).1 (prismPrevProd ((u₁, w₁), (u₂, w₂))).2 := by
  decide

private lemma prismPrev_next :
    ∀ (u₁ u₂ : Fin 4) (w₁ w₂ : Fin 3),
      (cycleGraph 4 □ pathGraph 3).Adj (u₁, w₁) (u₂, w₂) →
        prismPrevProd (prismNextProd ((u₁, w₁), (u₂, w₂))) = ((u₁, w₁), (u₂, w₂)) := by
  decide

private lemma prismNext_prev :
    ∀ (u₁ u₂ : Fin 4) (w₁ w₂ : Fin 3),
      (cycleGraph 4 □ pathGraph 3).Adj (u₁, w₁) (u₂, w₂) →
        prismNextProd (prismPrevProd ((u₁, w₁), (u₂, w₂))) = ((u₁, w₁), (u₂, w₂)) := by
  decide

private lemma prismNextProd_fst :
    ∀ (u₁ u₂ : Fin 4) (w₁ w₂ : Fin 3),
      (prismNextProd ((u₁, w₁), (u₂, w₂))).1 = (u₁, w₁) := by
  decide

private def prismRot : Perm (cycleGraph 4 □ pathGraph 3).Dart where
  toFun d :=
    ⟨prismNextProd d.toProd, prismNextProd_adj d.fst.1 d.snd.1 d.fst.2 d.snd.2 d.adj⟩
  invFun d :=
    ⟨prismPrevProd d.toProd, prismPrevProd_adj d.fst.1 d.snd.1 d.fst.2 d.snd.2 d.adj⟩
  left_inv d :=
    Dart.ext _ _ (prismPrev_next d.fst.1 d.snd.1 d.fst.2 d.snd.2 d.adj)
  right_inv d :=
    Dart.ext _ _ (prismNext_prev d.fst.1 d.snd.1 d.fst.2 d.snd.2 d.adj)

private lemma prismRot_iterate (k : ℕ) (d : (cycleGraph 4 □ pathGraph 3).Dart) :
    ((prismRot ^ k) d).toProd = prismNextProd^[k] d.toProd := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

private lemma prismFace_iterate (k : ℕ) (d : (cycleGraph 4 □ pathGraph 3).Dart) :
    ((rotationFacePerm (cycleGraph 4 □ pathGraph 3) prismRot ^ k) d).toProd =
      prismFaceProd^[k] d.toProd := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

private lemma isQuadRotation_prismRot :
    IsQuadRotation (cycleGraph 4 □ pathGraph 3) prismRot := by
  let G := cycleGraph 4 □ pathGraph 3
  have hcyc : ∀ (u₁ u₂ : Fin 4) (w₁ w₂ : Fin 3), G.Adj (u₁, w₁) (u₂, w₂) →
      ∃ t : Fin 4,
        prismNextProd^[t.val] ((u₁, w₁), (u₁ + 1, w₁)) = ((u₁, w₁), (u₂, w₂)) := by
    decide
  have hrot : IsGraphRotation G prismRot := isGraphRotation_of_fst_zpow
    (fun d ↦ prismNextProd_fst d.fst.1 d.snd.1 d.fst.2 d.snd.2)
    (fun d₁ d₂ hfst ↦ by
      let x := d₁.fst
      let base : G.Dart := ⟨(x, (x.1 + 1, x.2)), by simp [G, cycleGraph_adj]⟩
      have hadj₂ : G.Adj x d₂.snd := by
        change G.Adj d₁.fst d₂.snd
        rw [hfst]
        exact d₂.adj
      obtain ⟨t₁, ht₁⟩ := hcyc x.1 d₁.snd.1 x.2 d₁.snd.2 d₁.adj
      obtain ⟨t₂, ht₂⟩ := hcyc x.1 d₂.snd.1 x.2 d₂.snd.2 hadj₂
      have h1 : (prismRot ^ (t₁.val : ℤ)) base = d₁ := by
        rw [zpow_natCast]
        refine Dart.ext _ _ ?_
        change ((prismRot ^ t₁.val) base).toProd = d₁.toProd
        rw [prismRot_iterate]
        exact ht₁
      have h2 : (prismRot ^ (t₂.val : ℤ)) base = d₂ := by
        rw [zpow_natCast]
        refine Dart.ext _ _ ?_
        change ((prismRot ^ t₂.val) base).toProd = d₂.toProd
        rw [prismRot_iterate]
        exact ht₂.trans (Prod.ext hfst rfl)
      exact (Perm.SameCycle.symm ⟨t₁.val, h1⟩).trans ⟨t₂.val, h2⟩)
  have hperProd : ∀ (u₁ u₂ : Fin 4) (w₁ w₂ : Fin 3), G.Adj (u₁, w₁) (u₂, w₂) →
      let p := ((u₁, w₁), (u₂, w₂))
      prismFaceProd^[4] p = p ∧ prismFaceProd p ≠ p ∧
        prismFaceProd^[2] p ≠ p ∧ prismFaceProd^[3] p ≠ p := by
    decide
  refine isQuadRotation_of_period_four hrot fun d ↦ ?_
  have hp := hperProd d.fst.1 d.snd.1 d.fst.2 d.snd.2 d.adj
  have h1 : (rotationFacePerm G prismRot d).toProd = prismFaceProd d.toProd := rfl
  have h2 : ((rotationFacePerm G prismRot)^[2] d).toProd = prismFaceProd^[2] d.toProd := rfl
  have h3 : ((rotationFacePerm G prismRot)^[3] d).toProd = prismFaceProd^[3] d.toProd := rfl
  have h4 : ((rotationFacePerm G prismRot)^[4] d).toProd = prismFaceProd^[4] d.toProd := rfl
  exact ⟨Dart.ext _ _ (h4.trans hp.1),
    fun e ↦ hp.2.1 (h1.symm.trans (congrArg Dart.toProd e)),
    fun e ↦ hp.2.2.1 (h2.symm.trans (congrArg Dart.toProd e)),
    fun e ↦ hp.2.2.2 (h3.symm.trans (congrArg Dart.toProd e))⟩

/-- Joint-hypothesis non-vacuity witness for four-edge handle surgery (`additionalQuadFaces`):
the connected bipartite prism `cycleGraph 4 □ pathGraph 3` equipped with `prismRot` admits a
quadrilateral rotation system with `10` faces and genus `0`, and attaching a four-edge handle
between its two vertex-disjoint, non-adjacent quadrilateral end cycles yields a valid graph
rotation system with `12` quadrilateral faces and rotation genus `1`. -/
theorem nonvacuity_additionalQuadFaces :
    let G := cycleGraph 4 □ pathGraph 3
    ∃ (ρ : Perm G.Dart) (d₀ e₀ : G.Dart)
      (hv_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst))
      (hw_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) e₀).fst))
      (hdj : ∀ i j : Fin 4,
        ((rotationFacePerm G ρ ^ i.val) d₀).fst ≠ ((rotationFacePerm G ρ ^ j.val) e₀).fst)
      (hnadj : ∀ i : Fin 4, ¬ G.Adj ((rotationFacePerm G ρ ^ i.val) d₀).fst
          ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst),
      G.Connected ∧ G.IsBipartite ∧ IsQuadRotation G ρ ∧
        rotationFaceDegree G ρ (rotationFaceOf G ρ d₀) = 4 ∧
        rotationFaceDegree G ρ (rotationFaceOf G ρ e₀) = 4 ∧
        Fintype.card {f : RotationFace G ρ // rotationFaceDegree G ρ f = 4} = 10 ∧
        rotationGenus G ρ = 0 ∧
        let v : Fin 4 → Fin 4 × Fin 3 := fun i ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst
        let w : Fin 4 → Fin 4 × Fin 3 := fun i ↦ ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst
        let G' := handleAddGraph G v w
        let ρ' := handleAddRot ρ d₀ e₀ hv_inj hw_inj hdj hnadj
        IsGraphRotation G' ρ' ∧
          Fintype.card {f : RotationFace G' ρ' // rotationFaceDegree G' ρ' f = 4} =
            Fintype.card {f : RotationFace G ρ // rotationFaceDegree G ρ f = 4} + 2 ∧
          rotationGenus G' ρ' = rotationGenus G ρ + 1 := by
  intro G
  let d₀ : G.Dart := ⟨((0, 0), (3, 0)), by decide⟩
  let e₀ : G.Dart := ⟨((0, 2), (1, 2)), by decide⟩
  have hconn : G.Connected :=
    (connected_cycleGraph_add_one (n := 3)).boxProd (connected_pathGraph.mpr (by decide))
  have hbip : G.IsBipartite :=
    isBipartite_boxProd_iff.mpr ⟨isBipartite_cycleGraph_even 2, isBipartite_pathGraph 3⟩
  have hquad : IsQuadRotation G prismRot := isQuadRotation_prismRot
  have hv_inj : Function.Injective
      (fun i : Fin 4 ↦ ((rotationFacePerm G prismRot ^ i.val) d₀).fst) := by
    intro i j hij
    change ((rotationFacePerm G prismRot ^ i.val) d₀).toProd.1 =
      ((rotationFacePerm G prismRot ^ j.val) d₀).toProd.1 at hij
    rw [prismFace_iterate, prismFace_iterate] at hij
    have hdec : ∀ a b : Fin 4,
        (prismFaceProd^[a.val] ((0, 0), (3, 0))).1 =
          (prismFaceProd^[b.val] ((0, 0), (3, 0))).1 → a = b := by
      decide
    exact hdec i j hij
  have hw_inj : Function.Injective
      (fun i : Fin 4 ↦ ((rotationFacePerm G prismRot ^ i.val) e₀).fst) := by
    intro i j hij
    change ((rotationFacePerm G prismRot ^ i.val) e₀).toProd.1 =
      ((rotationFacePerm G prismRot ^ j.val) e₀).toProd.1 at hij
    rw [prismFace_iterate, prismFace_iterate] at hij
    have hdec : ∀ a b : Fin 4,
        (prismFaceProd^[a.val] ((0, 2), (1, 2))).1 =
          (prismFaceProd^[b.val] ((0, 2), (1, 2))).1 → a = b := by
      decide
    exact hdec i j hij
  have hdj : ∀ i j : Fin 4,
      ((rotationFacePerm G prismRot ^ i.val) d₀).fst ≠
        ((rotationFacePerm G prismRot ^ j.val) e₀).fst := by
    intro i j hij
    change ((rotationFacePerm G prismRot ^ i.val) d₀).toProd.1 =
      ((rotationFacePerm G prismRot ^ j.val) e₀).toProd.1 at hij
    rw [prismFace_iterate, prismFace_iterate] at hij
    have hdec : ∀ a b : Fin 4,
        (prismFaceProd^[a.val] ((0, 0), (3, 0))).1 ≠
          (prismFaceProd^[b.val] ((0, 2), (1, 2))).1 := by
      decide
    exact hdec i j hij
  have hnadj : ∀ i : Fin 4, ¬ G.Adj ((rotationFacePerm G prismRot ^ i.val) d₀).fst
      ((rotationFacePerm G prismRot ^ (3 - i).val) e₀).fst := by
    intro i hadj
    change G.Adj ((rotationFacePerm G prismRot ^ i.val) d₀).toProd.1
      ((rotationFacePerm G prismRot ^ (3 - i).val) e₀).toProd.1 at hadj
    rw [prismFace_iterate, prismFace_iterate] at hadj
    have hdec : ∀ a : Fin 4, ¬ G.Adj (prismFaceProd^[a.val] ((0, 0), (3, 0))).1
        (prismFaceProd^[(3 - a).val] ((0, 2), (1, 2))).1 := by
      decide
    exact hdec i hadj
  have hdeg₁ : rotationFaceDegree G prismRot (rotationFaceOf G prismRot d₀) = 4 :=
    hquad.faceDegree_eq_four _
  have hdeg₂ : rotationFaceDegree G prismRot (rotationFaceOf G prismRot e₀) = 4 :=
    hquad.faceDegree_eq_four _
  obtain ⟨hrot', h4_add, hgen_add⟩ :=
    additionalQuadFaces hquad.isGraphRotation d₀ e₀ hdeg₁ hdeg₂ hv_inj hw_inj hdj hnadj
  have hE : G.edgeFinset.card = 20 := by
    rw [card_edgeFinset_boxProd, card_edgeFinset_cycleGraph (by decide),
      card_edgeFinset_pathGraph (by decide)]
    decide
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  rw [hE] at h4F
  have hF : Fintype.card (RotationFace G prismRot) = 10 := by omega
  have h4_eq : Fintype.card {f : RotationFace G prismRot // rotationFaceDegree G prismRot f = 4} =
      Fintype.card (RotationFace G prismRot) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv hquad.faceDegree_eq_four)
  have heul := euler_formula hconn ⟨d₀⟩ hquad.isGraphRotation
  have hV : Fintype.card (Fin 4 × Fin 3) = 12 := by decide
  rw [hV, hE, hF] at heul
  have hgen0 : rotationGenus G prismRot = 0 := by omega
  exact ⟨prismRot, d₀, e₀, hv_inj, hw_inj, hdj, hnadj, hconn, hbip, hquad, hdeg₁, hdeg₂,
    h4_eq.trans hF, hgen0, hrot', h4_add, hgen_add hconn⟩

/-- Joint-hypothesis non-vacuity witness for the main orientable genus formulas at `i = 1`,
`r = 2`, `j = 1` on connected non-degenerate graphs:
* `repCube 1 4 □ cycleGraph 4` has orientable genus `9`;
* `repCube 1 4 □ repCycle 1 (fun _ ↦ 2)` has orientable genus `9`;
* `repCycle 1 (fun _ ↦ 2) □ completeBipartiteGraph (Fin 4) (Fin 4)` (in the regime `r = 2 > 1 = j`)
  has orientable genus `9`;
* `repCube 1 4 □ pathGraph 2` has orientable genus `3` and `repCube 1 4 □ pathGraph 4` has
  orientable genus `7`;
* `repCube 1 4 □ repEvenPath 1 (fun _ ↦ 2)` has orientable genus `7`. -/
theorem nonvacuity_mainGenusFormulas :
    (repCube 1 4 □ cycleGraph 4).Connected ∧
      (repCube 1 4 □ cycleGraph 4).graphGenus = 9 ∧
      (repCube 1 4 □ repCycle 1 (fun _ ↦ 2)).Connected ∧
      (repCube 1 4 □ repCycle 1 (fun _ ↦ 2)).graphGenus = 9 ∧
      (repCycle 1 (fun _ ↦ 2) □ completeBipartiteGraph (Fin 4) (Fin 4)).Connected ∧
      (repCycle 1 (fun _ ↦ 2) □ completeBipartiteGraph (Fin 4) (Fin 4)).graphGenus = 9 ∧
      (repCube 1 4 □ pathGraph 2).Connected ∧
      ((repCube 1 4 □ pathGraph 2).graphGenus : ℤ) = 3 ∧
      (repCube 1 4 □ pathGraph 4).Connected ∧
      ((repCube 1 4 □ pathGraph 4).graphGenus : ℤ) = 7 ∧
      (repCube 1 4 □ repEvenPath 1 (fun _ ↦ 2)).Connected ∧
      ((repCube 1 4 □ repEvenPath 1 (fun _ ↦ 2)).graphGenus : ℚ) = 7 := by
  have hconnCube : (repCube 1 4).Connected := connected_repCube 1 (by decide)
  have hconnRepC : (repCycle 1 (fun _ ↦ 2)).Connected := connected_repCycle fun _ ↦ by decide
  have h1 := graphGenus_repCube_boxProd_cycleGraph 1 2 2 le_rfl (by decide) le_rfl
  norm_num at h1
  have h2 := graphGenus_repCube_boxProd_repCycle 1 2 1 (fun _ ↦ 2) le_rfl (by decide) le_rfl
    (fun _ ↦ le_rfl)
  norm_num at h2
  have h3 := graphGenus_repCycle_boxProd_completeBipartiteGraph 2 1 (fun _ ↦ 2)
    (by decide) le_rfl (fun _ ↦ le_rfl)
  norm_num at h3
  have h4 := graphGenus_repCube_boxProd_pathGraph 1 2 1 le_rfl (by decide) le_rfl
  norm_num at h4
  have h5 := graphGenus_repCube_boxProd_pathGraph 1 2 2 le_rfl (by decide) (by decide)
  norm_num at h5
  have h6 := graphGenus_repCube_boxProd_repEvenPath 1 2 1 (fun _ ↦ 2) le_rfl (by decide) le_rfl
    (fun _ ↦ by decide)
  norm_num at h6
  exact ⟨hconnCube.boxProd (connected_cycleGraph_add_one (n := 3)), h1,
    hconnCube.boxProd hconnRepC, h2,
    hconnRepC.boxProd (connected_completeBipartiteGraph_fin (by decide) (by decide)), h3,
    hconnCube.boxProd (connected_pathGraph.mpr (by decide)), h4,
    hconnCube.boxProd (connected_pathGraph.mpr (by decide)), h5,
    hconnCube.boxProd (connected_repEvenPath fun _ ↦ by decide), h6⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_05368
