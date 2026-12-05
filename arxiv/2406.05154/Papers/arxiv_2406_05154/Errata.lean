module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Nemeth, Kurt Nihei, Alex Loddoch,
   Anusha Sekar, Ken Bube, John Washbourne, Luke Decker, Sam Kaplan, Chunling Wu, Andrey
   Shabelansky, Milad Bader, Ovidiu Cristea, Ziyi Yin, "Superstep wavefield propagation",
   arXiv:2406.05154 (v1), https://arxiv.org/abs/2406.05154v1, DOI:
   https://doi.org/10.1016/j.wavemoti.2024.103489. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2406_05154.SecondOrder

/-!
# Source Discrepancy Verification and Repair (`eq:appSecondOrderB6`)

Verifies the index-shift discrepancy in Appendix E (`Superstepping_main.tex:1908–1911`,
`eq:appSecondOrderB6`) of Nemeth et al., *Superstep wavefield propagation* (`arXiv:2406.05154v1`),
which states `G_{k+1} ^ 2 - G_{k-2} G_k = I`.

## Main declarations

* `Papers.arxiv_2406_05154.eq_appSecondOrderB6_scalar_counterexample`: explicit symmetric `1 × 1`
  witness `G = 2 I` at `k = 2` where `(G_3 ^ 2 - G_0 G_2)_{0,0} = 13 ≠ 1`.
* `Papers.arxiv_2406_05154.eq_appSecondOrderB6_acoustic1D_counterexample`: explicit 1D Dirichlet
  acoustic second-order step operator `G = 2 I - (1 / 4) L_{2, 1}` satisfying all standing and
  local assumptions (`G.IsSymm`, `S(1) ∈ Sp(4, ℝ)`, `(1 / 4) L_{2, 1}` positive definite) where
  `G_3 ^ 2 - G_0 G_2 ≠ 1` at `k = 2`.
* `Papers.arxiv_2406_05154.eq_appSecondOrderB6_repair`: sharp verified Casorati identity
  `G_{k-1} ^ 2 - G_{k-2} G_k = 1` (and shifted `G_k ^ 2 - G_{k-1} G_{k+1} = 1`).

## Source correspondence

* Appendix E (`Superstepping_main.tex`, lines 1908–1911, `eq:appSecondOrderB6`).

## Formalization Notes

* Equation `eq:appSecondOrderB6` writes `G_{k+1} ^ 2 - G_{k-2} G_k = I`; the true Casorati
  identity derived from `eq:appSecondOrderB5` is `G_{k-1} ^ 2 - G_{k-2} G_k = I`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_05154

/-- `1 × 1` symmetric counterexample to `eq:appSecondOrderB6` (`G_{k+1}^2 - G_{k-2} G_k = I`)
at `k = 2` with `G = 2 • 1`: the `(0, 0)` entry equals `13 ≠ 1`. -/
theorem eq_appSecondOrderB6_scalar_counterexample :
    let G : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    G.IsSymm ∧ secondOrderStepMatrix G ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
      (secondOrderPropOp G ((2 : ℤ) + 1) ^ 2 -
        secondOrderPropOp G ((2 : ℤ) - 2) * secondOrderPropOp G 2) 0 0 = 13 := by
  intro G
  have hsym : G.IsSymm := (Matrix.isSymm_one).smul (2 : ℝ)
  refine ⟨hsym, (secondOrderStepMatrix_mem_symplecticGroup_iff G).2 hsym, ?_⟩
  have h3 : secondOrderPropOp G ((2 : ℤ) + 1) = G ^ 3 - 2 • G := by
    simpa [show (2 : ℤ) + 1 = 3 by norm_num] using secondOrderPropOp_three G
  have h0 : secondOrderPropOp G ((2 : ℤ) - 2) = 1 := by
    simp
  have h2 : secondOrderPropOp G 2 = G ^ 2 - 1 := secondOrderPropOp_two G
  rw [h3, h0, h2, Matrix.one_mul, two_smul]
  simp [G, pow_succ, Matrix.mul_apply]
  norm_num

/-- Genuine 1D Dirichlet acoustic counterexample to `eq:appSecondOrderB6` (`k = 2`) on `Fin 2`
with `G = 2 • 1 - (1 / 4 : ℝ) • Matrix.dirichletLaplacian1D 2 1`, satisfying `G.IsSymm`,
`secondOrderStepMatrix G ∈ Sp(4, ℝ)`, and positive definiteness of `(1 / 4) • L_{2, 1}`. -/
theorem eq_appSecondOrderB6_acoustic1D_counterexample :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.dirichletLaplacian1D 2 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 4 : ℝ) • L
    L.PosDef ∧ G.IsSymm ∧ secondOrderStepMatrix G ∈ Matrix.symplecticGroup (Fin 2) ℝ ∧
      secondOrderPropOp G ((2 : ℤ) + 1) ^ 2 -
        secondOrderPropOp G ((2 : ℤ) - 2) * secondOrderPropOp G 2 ≠ 1 := by
  intro L G
  have hLpos : L.PosDef := Matrix.posDef_dirichletLaplacian1D 2 one_ne_zero
  have hLsym : L.IsSymm := Matrix.isSymm_dirichletLaplacian1D 2 1
  have hGsym : G.IsSymm := (Matrix.isSymm_one.smul 2).sub (hLsym.smul (1 / 4 : ℝ))
  refine ⟨hLpos, hGsym, (secondOrderStepMatrix_mem_symplecticGroup_iff G).2 hGsym, ?_⟩
  intro heq
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  have h3 : secondOrderPropOp G ((2 : ℤ) + 1) = G ^ 3 - 2 • G := by
    simpa [show (2 : ℤ) + 1 = 3 by norm_num] using secondOrderPropOp_three G
  have h0 : secondOrderPropOp G ((2 : ℤ) - 2) = 1 := by simp
  have h2 : secondOrderPropOp G 2 = G ^ 2 - 1 := secondOrderPropOp_two G
  rw [h3, h0, h2, Matrix.one_mul, two_smul] at hentry
  simp [G, L, two_smul, pow_succ, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply] at hentry
  norm_num at hentry

/-- Sharp repaired Casorati identity replacing `eq:appSecondOrderB6`:
`G_{k-1} ^ 2 - G_{k-2} G_k = 1` for every matrix `G` over any ring and every `k : ℤ`. -/
theorem eq_appSecondOrderB6_repair {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (G : Matrix ι ι R) (k : ℤ) :
    secondOrderPropOp G (k - 1) ^ 2 - secondOrderPropOp G (k - 2) * secondOrderPropOp G k = 1 :=
  secondOrderPropOp_sq_sub_mul G k

/-- Shifted form of the repaired Casorati identity: `G_k ^ 2 - G_{k-1} G_{k+1} = 1`. -/
theorem eq_appSecondOrderB6_repair_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (G : Matrix ι ι R) (k : ℤ) :
    secondOrderPropOp G k ^ 2 - secondOrderPropOp G (k - 1) * secondOrderPropOp G (k + 1) = 1 :=
  secondOrderPropOp_sq_sub_mul_succ G k

end Papers.arxiv_2406_05154
