module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Wawrykow, "Homology generators and
   relations for the ordered configuration space of a star graph", arXiv:2401.13821v3,
   https://arxiv.org/abs/2401.13821, DOI: https://doi.org/10.1090/btran/241. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13821.MainTheorems

import Mathlib.Data.ZMod.Basic

/-!
# Exact Sharpness of $\mathrm{FI}_{k,o}$ Presentation Degrees for $k \in \{4, 5, 6\}$

This module establishes exact sharpness of the presentation-degree bounds from Theorem 1.2
of Nicholas Wawrykow, *Homology generators and relations for the
ordered configuration space of a star graph* (**arXiv:2401.13821v3**,
`RepStabStarGraphspostsubmissionfixes.tex`, Remark following
Theorem 1.2 on lines 1024–1030):

1. **Exactness at $(n + 1, k) \in \{(6, 4), (4, 6)\}$**:
   Using an explicit $8$-triangle octahedral $2$-cycle and a permutation-sign $2$-cocycle on
   $\Delta_{6, 4}^{\mathrm{lex}}$, we prove $H_2(|\Delta_{6, 4}|; R) \neq 0$ and
   $H_2(|\Delta_{4, 6}|; R) \neq 0$ for every ring $R$ in which `(8 : R) ≠ 0` (in particular
   $R = \mathbb{Z}$ and $R = \mathbb{Q}$), hence
   `¬ (starConfigHomologyModule 4 ℤ 1).IsPresentedInDegreeLE 5` and
   `¬ (starConfigHomologyModule 6 ℤ 1).IsPresentedInDegreeLE 3`.
2. **Sharpness at $k = 5$ — $3$-torsion in $H_2(|\Delta_{5, 5}|; \mathbb{Z})$ and exact degree $5$
   for $k = 5$**:
   Line 1028 of `RepStabStarGraphspostsubmissionfixes.tex` observes
   $H_2(N(\mathcal{U}_{5, 5}); \mathbb{Z}/2\mathbb{Z}) = 0$ and remarks: *"since there is no reason
   to believe that this complex has torsion, this would imply that
   $H_1(F_\bullet(\Gamma_5))$ can be presented in degree $4$."*
   In fact, $\Delta_{5, 5}$ has $3$-torsion ($H_2(|\Delta_{5, 5}|; \mathbb{Z}) \cong
   \mathbb{Z}/3\mathbb{Z}$ while $\beta_2(\Delta_{5, 5}; \mathbb{Q}) = 0$, Shareshian–Wachs 2007):
   using an explicit $8$-triangle $2$-cycle and an $\mathrm{AGL}(1, 5)^2$-invariant
   Vandermonde–determinant $\mathbb{Z}/3\mathbb{Z}$-cocycle on $\Delta_{5, 5}^{\mathrm{lex}}$, we
   prove both $H_2(|\Delta_{5, 5}|; \mathbb{Z}/3\mathbb{Z}) \neq 0$ and
   $H_2(|\Delta_{5, 5}|; \mathbb{Z}) \neq 0$. Consequently, over $\mathbb{Z}$ (and over
   $\mathbb{Z}/3\mathbb{Z}$), `starConfigHomologyModule 5 ℤ 1` is **not** presented in degree
   $\le 4$, yielding the unified iff `starConfigHomologyOne_int_isPresentedInDegreeLE_iff_all` for
   **all** $k \ge 4$.

## Main declarations

- `StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_six_four`,
  `StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_four_six`:
  non-vanishing of $H_2(|\Delta_{6, 4}|; R)$ and $H_2(|\Delta_{4, 6}|; R)$ for `(8 : R) ≠ 0`.
- `StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_five_five_zmod3`,
  `StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_five_five_int`:
  $3$-torsion non-vanishing $H_2(|\Delta_{5, 5}|; \mathbb{Z}/3\mathbb{Z}) \neq 0$ and
  $H_2(|\Delta_{5, 5}|; \mathbb{Z}) \neq 0$.
- `StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_five_of_four`,
  `StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_four_of_five`,
  `StarGraphConfig.not_starConfigHomologyOne_zmod3_isPresentedInDegreeLE_four_of_five`,
  `StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_three_of_six`,
  `StarGraphConfig.starConfigHomologyOne_int_isPresentedInDegreeLE_iff_all`:
  exact integral presentation degrees for every $k \ge 4$.

## Source correspondence

References are to `RepStabStarGraphspostsubmissionfixes.tex` (see `README.md#formalization-notes`
for discussion of the Remark on lines 1025–1028):

- Theorem 1.2 and Remark on lines 1024–1030:
  `StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_six_four`,
  `StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_four_six`,
  `StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_five_five_zmod3`,
  `StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_five_five_int`,
  `StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_five_of_four`,
  `StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_four_of_five`,
  `StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_three_of_six`,
  `StarGraphConfig.starConfigHomologyOne_int_isPresentedInDegreeLE_iff_all`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13821

open AbstractSimplicialComplex CategoryTheory Limits Topology TopologicalSpace AlgebraicTopology
open PreAbstractSimplicialComplex RepresentationStability

namespace StarGraphConfig

/-! ### Shared helpers for chessboard $3$-cells and involution cancellation -/

private lemma sum_eq_zero_of_involution_neg {α M : Type*} [Fintype α] [AddCommGroup M]
    (σ : Equiv.Perm α) (hinv : ∀ a, σ (σ a) = a) (hfree : ∀ a, σ a ≠ a)
    {f : α → M} (hneg : ∀ a, f (σ a) = -f a) : ∑ a : α, f a = 0 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let A : Finset α := Finset.univ.filter fun a ↦ e a < e (σ a)
  let B : Finset α := Finset.univ.filter fun a ↦ e (σ a) < e a
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact lt_asymm ha hb
  have hunion : A ∪ B = Finset.univ := by
    ext a
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne fun h ↦ hfree a (e.injective h.symm)
  have hB_eq : B = A.image σ := by
    ext a
    simp only [A, B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ha ↦ ⟨σ a, by simpa [hinv a] using ha, hinv a⟩,
      fun ⟨b, hb, hba⟩ ↦ hba ▸ by simpa [hinv b] using hb⟩
  rw [← hunion, Finset.sum_union hdisj, hB_eq, Finset.sum_image (fun a _ b _ h ↦ σ.injective h),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [hneg a, add_neg_cancel]

private lemma pair_ne_of_mem_chessboardComplexLex {m k : ℕ} {σ : Finset (Lex (Fin m × Fin k))}
    (hσ : σ ∈ chessboardComplexLex m k) {x y : Lex (Fin m × Fin k)}
    (hx : x ∈ σ) (hy : y ∈ σ) (hxy : x ≠ y) :
    (ofLex x).1 ≠ (ofLex y).1 ∧ (ofLex x).2 ≠ (ofLex y).2 := by
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff] at hσ
  exact hσ.2 (ofLex x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    (ofLex y) (Finset.mem_map.mpr ⟨y, hy, rfl⟩) fun h ↦ hxy (ofLex.injective h)

private lemma row_strictMono_of_three_cell {m k : ℕ}
    (d : RealizationCell (chessboardComplexLex m k) 3) {a b : Fin 4} (hab : a < b) :
    (ofLex (d.vertexEmbedding a)).1 < (ofLex (d.vertexEmbedding b)).1 := by
  have hsm := d.strictMono_vertexEmbedding hab
  have hne := pair_ne_of_mem_chessboardComplexLex d.1.2
    (d.image_vertexEmbedding ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
    (d.image_vertexEmbedding ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)) hsm.ne
  rcases Prod.Lex.lt_iff.mp hsm with h | ⟨heq, _⟩
  · exact h
  · exact (hne.1 heq).elim

private lemma col_ne_of_three_cell {m k : ℕ}
    (d : RealizationCell (chessboardComplexLex m k) 3) {a b : Fin 4} (hab : a ≠ b) :
    (ofLex (d.vertexEmbedding a)).2 ≠ (ofLex (d.vertexEmbedding b)).2 :=
  (pair_ne_of_mem_chessboardComplexLex d.1.2
    (d.image_vertexEmbedding ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
    (d.image_vertexEmbedding ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b))
    (d.vertexEmbedding.injective.ne hab)).2

private lemma face_image_mem_of_three_cell {m k : ℕ}
    (d : RealizationCell (chessboardComplexLex m k) 3) (r : Fin 4) :
    Finset.univ.image (d.vertexEmbedding ∘ r.succAbove) ∈ chessboardComplexLex m k := by
  let σ : Finset (Lex (Fin m × Fin k)) := d.1.1
  let τ : Finset (Lex (Fin m × Fin k)) := Finset.univ.image (d.vertexEmbedding ∘ r.succAbove)
  have hd : σ ∈ chessboardComplexLex m k := d.1.2
  have himg : Finset.univ.image d.vertexEmbedding = σ := d.image_vertexEmbedding
  change τ ∈ chessboardComplexLex m k
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff] at hd ⊢
  refine ⟨⟨ofLex (d.vertexEmbedding (r.succAbove 0)), Finset.mem_map.mpr
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0), rfl⟩⟩,
    fun x hx y hy hxy ↦ hd.2 x ?_ y ?_ hxy⟩
  · rcases Finset.mem_map.mp hx with ⟨_, hx', rfl⟩
    rcases Finset.mem_image.mp hx' with ⟨i, -, rfl⟩
    exact Finset.mem_map.mpr ⟨_, himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
  · rcases Finset.mem_map.mp hy with ⟨_, hy', rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨i, -, rfl⟩
    exact Finset.mem_map.mpr ⟨_, himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩

private lemma boundary_single_three_cell {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {R : Type*} [Ring R] (d : RealizationCell K 3) :
    TauCeti.OrderedSimplicialChain.boundary R 2 (Finsupp.single d (1 : R)) =
      ∑ r : Fin 4, (-1 : R) ^ r.val •
        TauCeti.OrderedSimplicialChain.tupleChain R (d.vertexEmbedding ∘ r.succAbove) := by
  have hmem : Finset.univ.image d.vertexEmbedding ∈ K := d.image_vertexEmbedding.symm ▸ d.1.2
  rw [← TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
    TauCeti.OrderedSimplicialChain.boundary_tupleChain hmem]

private lemma vertexEmbedding_eq_of_strictMono {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} {f : Fin (n + 1) → ι}
    (hf_mono : StrictMono f) (hf_mem : Finset.univ.image f ∈ K) :
    let c : RealizationCell K n :=
      ⟨⟨Finset.univ.image f, hf_mem⟩, by
        rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ, Fintype.card_fin]⟩
    ⇑c.vertexEmbedding = f := by
  intro c
  apply (c.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT hf_mono).mp
  have himg : Finset.univ.image c.vertexEmbedding = Finset.univ.image f := c.image_vertexEmbedding
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    congrArg (fun s : Finset ι ↦ (s : Set ι)) himg

private lemma neg_one_pow_three (R : Type) [Ring R] : (-1 : R) ^ 3 = -1 := by
  rw [pow_succ, sq, neg_mul_neg, one_mul, one_mul]

private lemma neg_one_pow_flip2 {R : Type} [Ring R] (x : Fin 2) :
    (-1 : R) ^ (x + 1).val = -((-1 : R) ^ x.val) := by
  fin_cases x <;> simp

private lemma flip2_self (x : Fin 2) : x + 1 + 1 = x := by fin_cases x <;> rfl
private lemma flip2_ne (x : Fin 2) : x + 1 ≠ x := by fin_cases x <;> decide

/-! ### 1. Octahedral $2$-cycle and cocycle on $\Delta_{6, 4}$ and $\Delta_{4, 6}$ -/

section SixFour

private def sixFourOctaTuple (b₀ b₁ b₂ : Fin 2) : Fin 3 → Lex (Fin 6 × Fin 4)
  | 0 => toLex (⟨b₀.val, by omega⟩, 0)
  | 1 => toLex (⟨2 + b₁.val, by omega⟩, 1)
  | 2 => toLex (⟨4 + b₂.val, by omega⟩, 2)

private lemma sixFourOctaTuple_strictMono (b₀ b₁ b₂ : Fin 2) :
    StrictMono (sixFourOctaTuple b₀ b₁ b₂) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · exact Prod.Lex.left _ _ (Fin.mk_lt_mk.mpr (by omega))
  · exact Prod.Lex.left _ _ (Fin.mk_lt_mk.mpr (by omega))
  · exact False.elim (by revert hij; decide)
  · exact (lt_irrefl _ hij).elim
  · exact Prod.Lex.left _ _ (Fin.mk_lt_mk.mpr (by omega))
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact (lt_irrefl _ hij).elim

private lemma sixFourOctaTuple_mem (b₀ b₁ b₂ : Fin 2) :
    Finset.univ.image (sixFourOctaTuple b₀ b₁ b₂) ∈ chessboardComplexLex 6 4 := by
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff]
  refine ⟨⟨ofLex (sixFourOctaTuple b₀ b₁ b₂ 0), Finset.mem_map.mpr
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0), rfl⟩⟩, ?_⟩
  intro u hu v hv huv
  rcases Finset.mem_map.mp hu with ⟨_, hu', rfl⟩
  rcases Finset.mem_map.mp hv with ⟨_, hv', rfl⟩
  rcases Finset.mem_image.mp hu' with ⟨i, -, rfl⟩
  rcases Finset.mem_image.mp hv' with ⟨j, -, rfl⟩
  have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
  have hcheck : ∀ (b₀ b₁ b₂ : Fin 2) (i j : Fin 3), i ≠ j →
      (ofLex (sixFourOctaTuple b₀ b₁ b₂ i)).1 ≠ (ofLex (sixFourOctaTuple b₀ b₁ b₂ j)).1 ∧
      (ofLex (sixFourOctaTuple b₀ b₁ b₂ i)).2 ≠ (ofLex (sixFourOctaTuple b₀ b₁ b₂ j)).2 := by
    decide
  exact hcheck b₀ b₁ b₂ i j hij

private def sixFourOctaCycle (R : Type) [Ring R] :
    TauCeti.OrderedSimplicialChain (chessboardComplexLex 6 4) R 2 :=
  ∑ b : Fin 2 × Fin 2 × Fin 2,
    ((-1 : R) ^ (b.1.val + b.2.1.val + b.2.2.val)) •
      TauCeti.OrderedSimplicialChain.tupleChain R (sixFourOctaTuple b.1 b.2.1 b.2.2)

private lemma outBoundary_sixFourOctaCycle (R : Type) [Ring R] :
    (chessboardComplexLex 6 4).outBoundary R 2 (sixFourOctaCycle R) = 0 := by
  rw [outBoundary_succ, sixFourOctaCycle, map_sum]
  simp_rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_tupleChain
    (sixFourOctaTuple_mem _ _ _), Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  fin_cases j
  · let σ : Equiv.Perm (Fin 2 × Fin 2 × Fin 2) :=
      (Equiv.addRight (1 : Fin 2)).prodCongr (Equiv.refl _)
    refine sum_eq_zero_of_involution_neg σ
      (fun ⟨b₀, b₁, b₂⟩ ↦ Prod.ext (flip2_self b₀) rfl)
      (fun ⟨b₀, _, _⟩ h ↦ flip2_ne b₀ (congrArg Prod.fst h))
      fun ⟨b₀, b₁, b₂⟩ ↦ ?_
    have ht : sixFourOctaTuple (b₀ + 1) b₁ b₂ ∘ (0 : Fin 3).succAbove =
        sixFourOctaTuple b₀ b₁ b₂ ∘ (0 : Fin 3).succAbove := by ext i; fin_cases i <;> rfl
    have hs : (-1 : R) ^ ((b₀ + 1).val + b₁.val + b₂.val) =
        -((-1 : R) ^ (b₀.val + b₁.val + b₂.val)) := by
      rw [pow_add, pow_add, neg_one_pow_flip2 b₀, neg_mul, neg_mul, pow_add, pow_add]
    change (-1 : R) ^ ((b₀ + 1).val + b₁.val + b₂.val) •
        ((-1 : R) ^ (0 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (sixFourOctaTuple (b₀ + 1) b₁ b₂ ∘ (0 : Fin 3).succAbove)) =
      -((-1 : R) ^ (b₀.val + b₁.val + b₂.val) •
        ((-1 : R) ^ (0 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (sixFourOctaTuple b₀ b₁ b₂ ∘ (0 : Fin 3).succAbove)))
    rw [ht, hs, neg_smul]
  · let σ : Equiv.Perm (Fin 2 × Fin 2 × Fin 2) :=
      (Equiv.refl _).prodCongr ((Equiv.addRight (1 : Fin 2)).prodCongr (Equiv.refl _))
    refine sum_eq_zero_of_involution_neg σ
      (fun ⟨b₀, b₁, b₂⟩ ↦ Prod.ext rfl (Prod.ext (flip2_self b₁) rfl))
      (fun ⟨_, b₁, _⟩ h ↦ flip2_ne b₁ (congrArg (fun x ↦ x.2.1) h))
      fun ⟨b₀, b₁, b₂⟩ ↦ ?_
    have ht : sixFourOctaTuple b₀ (b₁ + 1) b₂ ∘ (1 : Fin 3).succAbove =
        sixFourOctaTuple b₀ b₁ b₂ ∘ (1 : Fin 3).succAbove := by ext i; fin_cases i <;> rfl
    have hs : (-1 : R) ^ (b₀.val + (b₁ + 1).val + b₂.val) =
        -((-1 : R) ^ (b₀.val + b₁.val + b₂.val)) := by
      fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [neg_one_pow_three]
    change (-1 : R) ^ (b₀.val + (b₁ + 1).val + b₂.val) •
        ((-1 : R) ^ (1 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (sixFourOctaTuple b₀ (b₁ + 1) b₂ ∘ (1 : Fin 3).succAbove)) =
      -((-1 : R) ^ (b₀.val + b₁.val + b₂.val) •
        ((-1 : R) ^ (1 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (sixFourOctaTuple b₀ b₁ b₂ ∘ (1 : Fin 3).succAbove)))
    rw [ht, hs, neg_smul]
  · let σ : Equiv.Perm (Fin 2 × Fin 2 × Fin 2) :=
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.addRight (1 : Fin 2)))
    refine sum_eq_zero_of_involution_neg σ
      (fun ⟨b₀, b₁, b₂⟩ ↦ Prod.ext rfl (Prod.ext rfl (flip2_self b₂)))
      (fun ⟨_, _, b₂⟩ h ↦ flip2_ne b₂ (congrArg (fun x ↦ x.2.2) h))
      fun ⟨b₀, b₁, b₂⟩ ↦ ?_
    have ht : sixFourOctaTuple b₀ b₁ (b₂ + 1) ∘ (2 : Fin 3).succAbove =
        sixFourOctaTuple b₀ b₁ b₂ ∘ (2 : Fin 3).succAbove := by ext i; fin_cases i <;> rfl
    have hs : (-1 : R) ^ (b₀.val + b₁.val + (b₂ + 1).val) =
        -((-1 : R) ^ (b₀.val + b₁.val + b₂.val)) := by
      fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [neg_one_pow_three]
    change (-1 : R) ^ (b₀.val + b₁.val + (b₂ + 1).val) •
        ((-1 : R) ^ (2 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (sixFourOctaTuple b₀ b₁ (b₂ + 1) ∘ (2 : Fin 3).succAbove)) =
      -((-1 : R) ^ (b₀.val + b₁.val + b₂.val) •
        ((-1 : R) ^ (2 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (sixFourOctaTuple b₀ b₁ b₂ ∘ (2 : Fin 3).succAbove)))
    rw [ht, hs, neg_smul]

private def sgnColTriple (c₀ c₁ c₂ : Fin 4) : ℤ :=
  let c₃ : ℕ := 6 - (c₀.val + c₁.val + c₂.val)
  let inv := (if c₀.val > c₁.val then 1 else 0) + (if c₀.val > c₂.val then 1 else 0) +
    (if c₀.val > c₃ then 1 else 0) + (if c₁.val > c₂.val then 1 else 0) +
    (if c₁.val > c₃ then 1 else 0) + (if c₂.val > c₃ then 1 else 0)
  (-1 : ℤ) ^ inv

private def sixFourTriVal (v₀ v₁ v₂ : Fin 6 × Fin 4) : ℤ :=
  if v₀.1.val / 2 = 0 ∧ v₁.1.val / 2 = 1 ∧ v₂.1.val / 2 = 2 then
    ((-1 : ℤ) ^ (v₀.1.val + v₁.1.val + v₂.1.val)) * sgnColTriple v₀.2 v₁.2 v₂.2
  else 0

private def sixFourCocycle (R : Type) [Ring R] :
    TauCeti.OrderedSimplicialChain (chessboardComplexLex 6 4) R 2 →ₗ[R] R :=
  Finsupp.linearCombination R fun c ↦
    (sixFourTriVal (ofLex (c.vertexEmbedding 0)) (ofLex (c.vertexEmbedding 1))
      (ofLex (c.vertexEmbedding 2)) : R)

private lemma sixFourCocycle_tupleChain_of_strictMono (R : Type) [Ring R]
    {f : Fin 3 → Lex (Fin 6 × Fin 4)} (hf_mono : StrictMono f)
    (hf_mem : Finset.univ.image f ∈ chessboardComplexLex 6 4) :
    sixFourCocycle R (TauCeti.OrderedSimplicialChain.tupleChain R f) =
      (sixFourTriVal (ofLex (f 0)) (ofLex (f 1)) (ofLex (f 2)) : R) := by
  let c : RealizationCell (chessboardComplexLex 6 4) 2 :=
    ⟨⟨Finset.univ.image f, hf_mem⟩, by
      rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ, Fintype.card_fin]⟩
  have hvemb : ⇑c.vertexEmbedding = f := vertexEmbedding_eq_of_strictMono hf_mono hf_mem
  rw [← hvemb, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
    sixFourCocycle, Finsupp.linearCombination_single, one_smul]

private lemma sgnColTriple_four_check :
    ∀ c₀ : Fin 4, ∀ c₁ : Fin 4, ∀ c₂ : Fin 4, ∀ c₃ : Fin 4,
      (c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) →
      (sgnColTriple c₁ c₂ c₃ == -sgnColTriple c₀ c₂ c₃ &&
        sgnColTriple c₀ c₁ c₃ == -sgnColTriple c₀ c₂ c₃ &&
        sgnColTriple c₀ c₁ c₂ == sgnColTriple c₀ c₂ c₃) = true := by decide

private lemma sixFourRow_four_check :
    ∀ r₀ : Fin 6, ∀ r₁ : Fin 6, ∀ r₂ : Fin 6, ∀ r₃ : Fin 6,
      (r₀ < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃) →
      ((if r₁.val / 2 = 0 ∧ r₂.val / 2 = 1 ∧ r₃.val / 2 = 2 then
          (-1 : ℤ) ^ (r₁.val + r₂.val + r₃.val) else 0) +
        (if r₀.val / 2 = 0 ∧ r₂.val / 2 = 1 ∧ r₃.val / 2 = 2 then
          (-1 : ℤ) ^ (r₀.val + r₂.val + r₃.val) else 0) +
        (if r₀.val / 2 = 0 ∧ r₁.val / 2 = 1 ∧ r₃.val / 2 = 2 then
          (-1 : ℤ) ^ (r₀.val + r₁.val + r₃.val) else 0) +
        (if r₀.val / 2 = 0 ∧ r₁.val / 2 = 1 ∧ r₂.val / 2 = 2 then
          (-1 : ℤ) ^ (r₀.val + r₁.val + r₂.val) else 0) == 0) = true := by decide

private lemma sixFourCocycle_boundary_eq_zero (R : Type) [Ring R]
    (w : TauCeti.OrderedSimplicialChain (chessboardComplexLex 6 4) R 3) :
    sixFourCocycle R (TauCeti.OrderedSimplicialChain.boundary R 2 w) = 0 := by
  suffices h : (sixFourCocycle R).comp
      (TauCeti.OrderedSimplicialChain.boundary
        (K := chessboardComplexLex 6 4) R 2) = 0 from DFunLike.congr_fun h w
  refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [boundary_single_three_cell d, map_sum]
  have hface_val : ∀ r : Fin 4,
      sixFourCocycle R ((-1 : R) ^ r.val •
        TauCeti.OrderedSimplicialChain.tupleChain R (d.vertexEmbedding ∘ r.succAbove)) =
      (-1 : R) ^ r.val * (sixFourTriVal (ofLex (d.vertexEmbedding (r.succAbove 0)))
        (ofLex (d.vertexEmbedding (r.succAbove 1)))
        (ofLex (d.vertexEmbedding (r.succAbove 2))) : R) := fun r ↦ by
    rw [map_smul, sixFourCocycle_tupleChain_of_strictMono R
      (d.strictMono_vertexEmbedding.comp (Fin.strictMono_succAbove r))
      (face_image_mem_of_three_cell d r), smul_eq_mul]
    rfl
  simp_rw [hface_val]
  rw [Fin.sum_univ_four]
  let u₀ := ofLex (d.vertexEmbedding 0)
  let u₁ := ofLex (d.vertexEmbedding 1)
  let u₂ := ofLex (d.vertexEmbedding 2)
  let u₃ := ofLex (d.vertexEmbedding 3)
  have hsgn_b := sgnColTriple_four_check u₀.2 u₁.2 u₂.2 u₃.2
    ⟨col_ne_of_three_cell d (by decide), col_ne_of_three_cell d (by decide),
     col_ne_of_three_cell d (by decide), col_ne_of_three_cell d (by decide),
     col_ne_of_three_cell d (by decide), col_ne_of_three_cell d (by decide)⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hsgn_b
  have hrow_b := sixFourRow_four_check u₀.1 u₁.1 u₂.1 u₃.1
    ⟨row_strictMono_of_three_cell d (by decide), row_strictMono_of_three_cell d (by decide),
     row_strictMono_of_three_cell d (by decide)⟩
  rw [beq_iff_eq] at hrow_b
  have hZ : sixFourTriVal u₁ u₂ u₃ - sixFourTriVal u₀ u₂ u₃ +
      sixFourTriVal u₀ u₁ u₃ - sixFourTriVal u₀ u₁ u₂ = 0 := by
    simp only [sixFourTriVal, hsgn_b.1.1, hsgn_b.1.2, hsgn_b.2]
    have hlin :
        (if u₁.1.val / 2 = 0 ∧ u₂.1.val / 2 = 1 ∧ u₃.1.val / 2 = 2 then
            (-1 : ℤ) ^ (u₁.1.val + u₂.1.val + u₃.1.val) * -sgnColTriple u₀.2 u₂.2 u₃.2 else 0) -
          (if u₀.1.val / 2 = 0 ∧ u₂.1.val / 2 = 1 ∧ u₃.1.val / 2 = 2 then
            (-1 : ℤ) ^ (u₀.1.val + u₂.1.val + u₃.1.val) * sgnColTriple u₀.2 u₂.2 u₃.2 else 0) +
          (if u₀.1.val / 2 = 0 ∧ u₁.1.val / 2 = 1 ∧ u₃.1.val / 2 = 2 then
            (-1 : ℤ) ^ (u₀.1.val + u₁.1.val + u₃.1.val) * -sgnColTriple u₀.2 u₂.2 u₃.2 else 0) -
          (if u₀.1.val / 2 = 0 ∧ u₁.1.val / 2 = 1 ∧ u₂.1.val / 2 = 2 then
            (-1 : ℤ) ^ (u₀.1.val + u₁.1.val + u₂.1.val) * sgnColTriple u₀.2 u₂.2 u₃.2 else 0) =
        -((if u₁.1.val / 2 = 0 ∧ u₂.1.val / 2 = 1 ∧ u₃.1.val / 2 = 2 then
            (-1 : ℤ) ^ (u₁.1.val + u₂.1.val + u₃.1.val) else 0) +
          (if u₀.1.val / 2 = 0 ∧ u₂.1.val / 2 = 1 ∧ u₃.1.val / 2 = 2 then
            (-1 : ℤ) ^ (u₀.1.val + u₂.1.val + u₃.1.val) else 0) +
          (if u₀.1.val / 2 = 0 ∧ u₁.1.val / 2 = 1 ∧ u₃.1.val / 2 = 2 then
            (-1 : ℤ) ^ (u₀.1.val + u₁.1.val + u₃.1.val) else 0) +
          (if u₀.1.val / 2 = 0 ∧ u₁.1.val / 2 = 1 ∧ u₂.1.val / 2 = 2 then
            (-1 : ℤ) ^ (u₀.1.val + u₁.1.val + u₂.1.val) else 0)) *
          sgnColTriple u₀.2 u₂.2 u₃.2 := by
      split_ifs <;> ring
    rw [hlin, hrow_b, neg_zero, zero_mul]
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32]
  have hm1_3 : (-1 : R) ^ 3 = -1 := by rw [pow_succ, sq, neg_mul_neg, one_mul, one_mul]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, sq, neg_mul_neg, show (3 : Fin 4).val = 3 from rfl, hm1_3]
  have hcast := congrArg (Int.cast : ℤ → R) hZ
  push_cast at hcast
  calc (sixFourTriVal u₁ u₂ u₃ : R) + -(sixFourTriVal u₀ u₂ u₃ : R) +
        (sixFourTriVal u₀ u₁ u₃ : R) + -(sixFourTriVal u₀ u₁ u₂ : R)
    _ = (sixFourTriVal u₁ u₂ u₃ : R) - (sixFourTriVal u₀ u₂ u₃ : R) +
        (sixFourTriVal u₀ u₁ u₃ : R) - (sixFourTriVal u₀ u₁ u₂ : R) := by abel
    _ = 0 := hcast

private lemma sixFourCocycle_octaCycle_eq_eight (R : Type) [Ring R] :
    sixFourCocycle R (sixFourOctaCycle R) = 8 := by
  rw [sixFourOctaCycle, map_sum]
  have hm1_3 : (-1 : R) ^ 3 = -1 := by rw [pow_succ, sq, neg_mul_neg, one_mul, one_mul]
  have hterm : ∀ b : Fin 2 × Fin 2 × Fin 2,
      sixFourCocycle R (((-1 : R) ^ (b.1.val + b.2.1.val + b.2.2.val)) •
        TauCeti.OrderedSimplicialChain.tupleChain R (sixFourOctaTuple b.1 b.2.1 b.2.2)) = 1 := by
    rintro ⟨b₀, b₁, b₂⟩
    rw [map_smul, sixFourCocycle_tupleChain_of_strictMono R
      (sixFourOctaTuple_strictMono b₀ b₁ b₂) (sixFourOctaTuple_mem b₀ b₁ b₂), smul_eq_mul]
    have hcoeff : sixFourTriVal (ofLex (sixFourOctaTuple b₀ b₁ b₂ 0))
        (ofLex (sixFourOctaTuple b₀ b₁ b₂ 1)) (ofLex (sixFourOctaTuple b₀ b₁ b₂ 2)) =
        (-1 : ℤ) ^ (b₀.val + b₁.val + b₂.val) := by
      fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide
    rw [hcoeff]; push_cast
    fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [hm1_3]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- For any ring `R : Type` in which `(8 : R) ≠ 0` (in particular `R = ℤ` or `R = ℚ`),
`H₂(|chessboardComplex 6 4|; R) ≠ 0`. -/
theorem not_isZero_singularHomology_two_chessboardComplex_six_four (R : Type) [Ring R]
    (h8 : (8 : R) ≠ 0) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (chessboardComplex 6 4)))) := by
  intro hz
  have hord : IsZero ((TauCeti.orderedSimplicialChainComplex
      (chessboardComplexLex 6 4) R).homology 2) :=
    hz.of_iso (chessboardSingularHomologyIsoOrdered 6 4 R 2).symm
  let cls := (chessboardComplexLex 6 4).cycleHomologyClass 2 (sixFourOctaCycle R)
    (outBoundary_sixFourOctaCycle R)
  have hcls0 : cls = 0 := by simpa using ConcreteCategory.congr_hom (hord.eq_of_src (𝟙 _) 0) cls
  obtain ⟨w, hw⟩ := (cycleHomologyClass_eq_zero_iff (outBoundary_sixFourOctaCycle R)).mp hcls0
  have h0 := congrArg (sixFourCocycle R) hw
  rw [sixFourCocycle_boundary_eq_zero, sixFourCocycle_octaCycle_eq_eight] at h0
  exact h8 h0.symm

/-- Transpose counterpart: for any ring `R : Type` in which `(8 : R) ≠ 0` (in particular `R = ℤ`),
`H₂(|chessboardComplex 4 6|; R) ≠ 0`. -/
theorem not_isZero_singularHomology_two_chessboardComplex_four_six (R : Type) [Ring R]
    (h8 : (8 : R) ≠ 0) :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (chessboardComplex 4 6)))) := fun hz ↦
  not_isZero_singularHomology_two_chessboardComplex_six_four R h8
    (hz.of_iso (chessboardTransposeSingularHomologyIso 6 4 (ModuleCat.of R R) 2))

end SixFour

/-! ### 2. $3$-torsion $2$-cycle and Vandermonde cocycle on $\Delta_{5, 5}$ -/

section FiveFive

private def fiveFiveOctaTuple (b₀ b₁ b₂ : Fin 2) : Fin 3 → Lex (Fin 5 × Fin 5)
  | 0 => toLex (0, ⟨b₀.val, by omega⟩)
  | 1 => toLex (1, ⟨2 + b₁.val, by omega⟩)
  | 2 => toLex (⟨2 + b₂.val, by omega⟩, 4)

private lemma fiveFiveOctaTuple_strictMono :
    ∀ (b₀ b₁ b₂ : Fin 2), StrictMono (fiveFiveOctaTuple b₀ b₁ b₂) := by
  intro b₀ b₁ b₂ i j hij
  revert b₀ b₁ b₂ i j hij; decide

private lemma fiveFiveOctaTuple_mem (b₀ b₁ b₂ : Fin 2) :
    Finset.univ.image (fiveFiveOctaTuple b₀ b₁ b₂) ∈ chessboardComplexLex 5 5 := by
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff]
  refine ⟨⟨ofLex (fiveFiveOctaTuple b₀ b₁ b₂ 0), Finset.mem_map.mpr
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0), rfl⟩⟩, ?_⟩
  intro u hu v hv huv
  rcases Finset.mem_map.mp hu with ⟨_, hu', rfl⟩
  rcases Finset.mem_map.mp hv with ⟨_, hv', rfl⟩
  rcases Finset.mem_image.mp hu' with ⟨i, -, rfl⟩
  rcases Finset.mem_image.mp hv' with ⟨j, -, rfl⟩
  have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
  have hcheck : ∀ (b₀ b₁ b₂ : Fin 2) (i j : Fin 3), i ≠ j →
      (ofLex (fiveFiveOctaTuple b₀ b₁ b₂ i)).1 ≠ (ofLex (fiveFiveOctaTuple b₀ b₁ b₂ j)).1 ∧
      (ofLex (fiveFiveOctaTuple b₀ b₁ b₂ i)).2 ≠ (ofLex (fiveFiveOctaTuple b₀ b₁ b₂ j)).2 := by
    decide
  exact hcheck b₀ b₁ b₂ i j hij

private def fiveFiveTorsionCycle (R : Type) [Ring R] :
    TauCeti.OrderedSimplicialChain (chessboardComplexLex 5 5) R 2 :=
  ∑ b : Fin 2 × Fin 2 × Fin 2,
    ((-1 : R) ^ (b.1.val + b.2.1.val + b.2.2.val)) •
      TauCeti.OrderedSimplicialChain.tupleChain R (fiveFiveOctaTuple b.1 b.2.1 b.2.2)

private lemma outBoundary_fiveFiveTorsionCycle (R : Type) [Ring R] :
    (chessboardComplexLex 5 5).outBoundary R 2 (fiveFiveTorsionCycle R) = 0 := by
  rw [outBoundary_succ, fiveFiveTorsionCycle, map_sum]
  simp_rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_tupleChain
    (fiveFiveOctaTuple_mem _ _ _), Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  fin_cases j
  · let σ : Equiv.Perm (Fin 2 × Fin 2 × Fin 2) :=
      (Equiv.addRight (1 : Fin 2)).prodCongr (Equiv.refl _)
    refine sum_eq_zero_of_involution_neg σ
      (fun ⟨b₀, b₁, b₂⟩ ↦ Prod.ext (flip2_self b₀) rfl)
      (fun ⟨b₀, _, _⟩ h ↦ flip2_ne b₀ (congrArg Prod.fst h))
      fun ⟨b₀, b₁, b₂⟩ ↦ ?_
    have ht : fiveFiveOctaTuple (b₀ + 1) b₁ b₂ ∘ (0 : Fin 3).succAbove =
        fiveFiveOctaTuple b₀ b₁ b₂ ∘ (0 : Fin 3).succAbove := by ext i; fin_cases i <;> rfl
    have hs : (-1 : R) ^ ((b₀ + 1).val + b₁.val + b₂.val) =
        -((-1 : R) ^ (b₀.val + b₁.val + b₂.val)) := by
      fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [neg_one_pow_three]
    change (-1 : R) ^ ((b₀ + 1).val + b₁.val + b₂.val) •
        ((-1 : R) ^ (0 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (fiveFiveOctaTuple (b₀ + 1) b₁ b₂ ∘ (0 : Fin 3).succAbove)) =
      -((-1 : R) ^ (b₀.val + b₁.val + b₂.val) •
        ((-1 : R) ^ (0 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (fiveFiveOctaTuple b₀ b₁ b₂ ∘ (0 : Fin 3).succAbove)))
    rw [ht, hs, neg_smul]
  · let σ : Equiv.Perm (Fin 2 × Fin 2 × Fin 2) :=
      (Equiv.refl _).prodCongr ((Equiv.addRight (1 : Fin 2)).prodCongr (Equiv.refl _))
    refine sum_eq_zero_of_involution_neg σ
      (fun ⟨b₀, b₁, b₂⟩ ↦ Prod.ext rfl (Prod.ext (flip2_self b₁) rfl))
      (fun ⟨_, b₁, _⟩ h ↦ flip2_ne b₁ (congrArg (fun x ↦ x.2.1) h))
      fun ⟨b₀, b₁, b₂⟩ ↦ ?_
    have ht : fiveFiveOctaTuple b₀ (b₁ + 1) b₂ ∘ (1 : Fin 3).succAbove =
        fiveFiveOctaTuple b₀ b₁ b₂ ∘ (1 : Fin 3).succAbove := by ext i; fin_cases i <;> rfl
    have hs : (-1 : R) ^ (b₀.val + (b₁ + 1).val + b₂.val) =
        -((-1 : R) ^ (b₀.val + b₁.val + b₂.val)) := by
      fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [neg_one_pow_three]
    change (-1 : R) ^ (b₀.val + (b₁ + 1).val + b₂.val) •
        ((-1 : R) ^ (1 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (fiveFiveOctaTuple b₀ (b₁ + 1) b₂ ∘ (1 : Fin 3).succAbove)) =
      -((-1 : R) ^ (b₀.val + b₁.val + b₂.val) •
        ((-1 : R) ^ (1 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (fiveFiveOctaTuple b₀ b₁ b₂ ∘ (1 : Fin 3).succAbove)))
    rw [ht, hs, neg_smul]
  · let σ : Equiv.Perm (Fin 2 × Fin 2 × Fin 2) :=
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.addRight (1 : Fin 2)))
    refine sum_eq_zero_of_involution_neg σ
      (fun ⟨b₀, b₁, b₂⟩ ↦ Prod.ext rfl (Prod.ext rfl (flip2_self b₂)))
      (fun ⟨_, _, b₂⟩ h ↦ flip2_ne b₂ (congrArg (fun x ↦ x.2.2) h))
      fun ⟨b₀, b₁, b₂⟩ ↦ ?_
    have ht : fiveFiveOctaTuple b₀ b₁ (b₂ + 1) ∘ (2 : Fin 3).succAbove =
        fiveFiveOctaTuple b₀ b₁ b₂ ∘ (2 : Fin 3).succAbove := by ext i; fin_cases i <;> rfl
    have hs : (-1 : R) ^ (b₀.val + b₁.val + (b₂ + 1).val) =
        -((-1 : R) ^ (b₀.val + b₁.val + b₂.val)) := by
      fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [neg_one_pow_three]
    change (-1 : R) ^ (b₀.val + b₁.val + (b₂ + 1).val) •
        ((-1 : R) ^ (2 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (fiveFiveOctaTuple b₀ b₁ (b₂ + 1) ∘ (2 : Fin 3).succAbove)) =
      -((-1 : R) ^ (b₀.val + b₁.val + b₂.val) •
        ((-1 : R) ^ (2 : ℕ) • TauCeti.OrderedSimplicialChain.tupleChain R
          (fiveFiveOctaTuple b₀ b₁ b₂ ∘ (2 : Fin 3).succAbove)))
    rw [ht, hs, neg_smul]

private def fiveFiveVandermonde (v₀ v₁ v₂ : Fin 5 × Fin 5) : ZMod 3 :=
  let r₀ : ℕ := v₀.1.val; let c₀ : ℕ := v₀.2.val
  let r₁ : ℕ := v₁.1.val; let c₁ : ℕ := v₁.2.val
  let r₂ : ℕ := v₂.1.val; let c₂ : ℕ := v₂.2.val
  let dr := ((r₁ + 5 - r₀) * (r₂ + 5 - r₀) * (r₂ + 5 - r₁)) % 5
  let dc := ((c₁ + 5 - c₀) * (c₂ + 5 - c₀) * (c₂ + 5 - c₁)) % 5
  let det := ((r₁ + 5 - r₀) * (c₂ + 5 - c₀) + 25 - ((r₂ + 5 - r₀) * (c₁ + 5 - c₀)) % 5) % 5
  let q := (det * dr * dr * dc * dc * dc) % 5
  if q = 0 then 0 else if q = 1 ∨ q = 2 then 1 else 2

private lemma fiveFiveVandermonde_four_case (r₀ r₁ r₂ r₃ : Fin 5)
    (h : (r₀ = 0 ∧ r₁ = 1 ∧ r₂ = 2 ∧ r₃ = 3) ∨
      (r₀ = 0 ∧ r₁ = 1 ∧ r₂ = 2 ∧ r₃ = 4) ∨
      (r₀ = 0 ∧ r₁ = 1 ∧ r₂ = 3 ∧ r₃ = 4) ∨
      (r₀ = 0 ∧ r₁ = 2 ∧ r₂ = 3 ∧ r₃ = 4) ∨
      (r₀ = 1 ∧ r₁ = 2 ∧ r₂ = 3 ∧ r₃ = 4)) :
    ∀ c₀ : Fin 5, ∀ c₁ : Fin 5, ∀ c₂ : Fin 5, ∀ c₃ : Fin 5,
      (c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) →
      (fiveFiveVandermonde (r₁, c₁) (r₂, c₂) (r₃, c₃) -
        fiveFiveVandermonde (r₀, c₀) (r₂, c₂) (r₃, c₃) +
        fiveFiveVandermonde (r₀, c₀) (r₁, c₁) (r₃, c₃) -
        fiveFiveVandermonde (r₀, c₀) (r₁, c₁) (r₂, c₂) == 0) = true := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

private lemma fin5_strictMono_cases :
    ∀ r₀ : Fin 5, ∀ r₁ : Fin 5, ∀ r₂ : Fin 5, ∀ r₃ : Fin 5,
      (r₀ < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃) →
      (r₀ = 0 ∧ r₁ = 1 ∧ r₂ = 2 ∧ r₃ = 3) ∨
      (r₀ = 0 ∧ r₁ = 1 ∧ r₂ = 2 ∧ r₃ = 4) ∨
      (r₀ = 0 ∧ r₁ = 1 ∧ r₂ = 3 ∧ r₃ = 4) ∨
      (r₀ = 0 ∧ r₁ = 2 ∧ r₂ = 3 ∧ r₃ = 4) ∨
      (r₀ = 1 ∧ r₁ = 2 ∧ r₂ = 3 ∧ r₃ = 4) := by decide

private def fiveFiveCocycle :
    TauCeti.OrderedSimplicialChain (chessboardComplexLex 5 5) (ZMod 3) 2 →ₗ[ZMod 3] ZMod 3 :=
  Finsupp.linearCombination (ZMod 3) fun c ↦
    fiveFiveVandermonde (ofLex (c.vertexEmbedding 0)) (ofLex (c.vertexEmbedding 1))
      (ofLex (c.vertexEmbedding 2))

private lemma fiveFiveCocycle_tupleChain_of_strictMono
    {f : Fin 3 → Lex (Fin 5 × Fin 5)} (hf_mono : StrictMono f)
    (hf_mem : Finset.univ.image f ∈ chessboardComplexLex 5 5) :
    fiveFiveCocycle (TauCeti.OrderedSimplicialChain.tupleChain (ZMod 3) f) =
      fiveFiveVandermonde (ofLex (f 0)) (ofLex (f 1)) (ofLex (f 2)) := by
  let c : RealizationCell (chessboardComplexLex 5 5) 2 :=
    ⟨⟨Finset.univ.image f, hf_mem⟩, by
      rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ, Fintype.card_fin]⟩
  have hvemb : ⇑c.vertexEmbedding = f := vertexEmbedding_eq_of_strictMono hf_mono hf_mem
  rw [← hvemb, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
    fiveFiveCocycle, Finsupp.linearCombination_single, one_smul]

private lemma fiveFiveCocycle_boundary_eq_zero
    (w : TauCeti.OrderedSimplicialChain (chessboardComplexLex 5 5) (ZMod 3) 3) :
    fiveFiveCocycle (TauCeti.OrderedSimplicialChain.boundary (ZMod 3) 2 w) = 0 := by
  suffices h : fiveFiveCocycle.comp
      (TauCeti.OrderedSimplicialChain.boundary
        (K := chessboardComplexLex 5 5) (ZMod 3) 2) = 0 from DFunLike.congr_fun h w
  refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [boundary_single_three_cell d, map_sum]
  have hface_val : ∀ r : Fin 4,
      fiveFiveCocycle ((-1 : ZMod 3) ^ r.val •
        TauCeti.OrderedSimplicialChain.tupleChain (ZMod 3) (d.vertexEmbedding ∘ r.succAbove)) =
      (-1 : ZMod 3) ^ r.val * fiveFiveVandermonde (ofLex (d.vertexEmbedding (r.succAbove 0)))
        (ofLex (d.vertexEmbedding (r.succAbove 1)))
        (ofLex (d.vertexEmbedding (r.succAbove 2))) := fun r ↦ by
    rw [map_smul, fiveFiveCocycle_tupleChain_of_strictMono
      (d.strictMono_vertexEmbedding.comp (Fin.strictMono_succAbove r))
      (face_image_mem_of_three_cell d r), smul_eq_mul]
    rfl
  simp_rw [hface_val]
  rw [Fin.sum_univ_four]
  let u₀ := ofLex (d.vertexEmbedding 0)
  let u₁ := ofLex (d.vertexEmbedding 1)
  let u₂ := ofLex (d.vertexEmbedding 2)
  let u₃ := ofLex (d.vertexEmbedding 3)
  have h4 := fiveFiveVandermonde_four_case u₀.1 u₁.1 u₂.1 u₃.1
    (fin5_strictMono_cases u₀.1 u₁.1 u₂.1 u₃.1
      ⟨row_strictMono_of_three_cell d (by decide), row_strictMono_of_three_cell d (by decide),
       row_strictMono_of_three_cell d (by decide)⟩)
    u₀.2 u₁.2 u₂.2 u₃.2
    ⟨col_ne_of_three_cell d (by decide), col_ne_of_three_cell d (by decide),
     col_ne_of_three_cell d (by decide), col_ne_of_three_cell d (by decide),
     col_ne_of_three_cell d (by decide), col_ne_of_three_cell d (by decide)⟩
  rw [beq_iff_eq] at h4
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, sq, neg_mul_neg, show (3 : Fin 4).val = 3 from rfl,
    show (-1 : ZMod 3) ^ 3 = -1 by decide]
  calc fiveFiveVandermonde u₁ u₂ u₃ + -fiveFiveVandermonde u₀ u₂ u₃ +
        fiveFiveVandermonde u₀ u₁ u₃ + -fiveFiveVandermonde u₀ u₁ u₂
    _ = fiveFiveVandermonde u₁ u₂ u₃ - fiveFiveVandermonde u₀ u₂ u₃ +
        fiveFiveVandermonde u₀ u₁ u₃ - fiveFiveVandermonde u₀ u₁ u₂ := by abel
    _ = 0 := h4

private lemma fiveFiveCocycle_torsionCycle_ne_zero :
    fiveFiveCocycle (fiveFiveTorsionCycle (ZMod 3)) ≠ 0 := by
  rw [fiveFiveTorsionCycle, map_sum]
  have hterm : ∀ b : Fin 2 × Fin 2 × Fin 2,
      fiveFiveCocycle (((-1 : ZMod 3) ^ (b.1.val + b.2.1.val + b.2.2.val)) •
        TauCeti.OrderedSimplicialChain.tupleChain (ZMod 3)
          (fiveFiveOctaTuple b.1 b.2.1 b.2.2)) =
        ((-1 : ZMod 3) ^ (b.1.val + b.2.1.val + b.2.2.val)) *
          fiveFiveVandermonde (ofLex (fiveFiveOctaTuple b.1 b.2.1 b.2.2 0))
            (ofLex (fiveFiveOctaTuple b.1 b.2.1 b.2.2 1))
            (ofLex (fiveFiveOctaTuple b.1 b.2.1 b.2.2 2)) := fun ⟨b₀, b₁, b₂⟩ ↦ by
    rw [map_smul, fiveFiveCocycle_tupleChain_of_strictMono
      (fiveFiveOctaTuple_strictMono b₀ b₁ b₂) (fiveFiveOctaTuple_mem b₀ b₁ b₂), smul_eq_mul]
  simp_rw [hterm]
  decide

private lemma mapRange_intCast_zmod3_boundary
    (w : TauCeti.OrderedSimplicialChain (chessboardComplexLex 5 5) ℤ 3) :
    Finsupp.mapRange (Int.cast : ℤ → ZMod 3) Int.cast_zero
        (TauCeti.OrderedSimplicialChain.boundary ℤ 2 w) =
      TauCeti.OrderedSimplicialChain.boundary (ZMod 3) 2
        (Finsupp.mapRange (Int.cast : ℤ → ZMod 3) Int.cast_zero w) := by
  let f : TauCeti.OrderedSimplicialChain (chessboardComplexLex 5 5) ℤ 3 →+
      TauCeti.OrderedSimplicialChain (chessboardComplexLex 5 5) (ZMod 3) 2 :=
    (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 3))).comp
      (TauCeti.OrderedSimplicialChain.boundary (K := chessboardComplexLex 5 5) ℤ 2).toAddMonoidHom
  let g : TauCeti.OrderedSimplicialChain (chessboardComplexLex 5 5) ℤ 3 →+
      TauCeti.OrderedSimplicialChain (chessboardComplexLex 5 5) (ZMod 3) 2 :=
    (TauCeti.OrderedSimplicialChain.boundary
        (K := chessboardComplexLex 5 5) (ZMod 3) 2).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 3)))
  suffices h : f = g from DFunLike.congr_fun h w
  refine Finsupp.addHom_ext fun c a ↦ ?_
  simp only [f, g, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, Int.coe_castAddHom,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext d; simp [Finsupp.single_apply]

private lemma mapRange_intCast_zmod3_fiveFiveTorsionCycle :
    Finsupp.mapRange (Int.cast : ℤ → ZMod 3) Int.cast_zero (fiveFiveTorsionCycle ℤ) =
      fiveFiveTorsionCycle (ZMod 3) := by
  change (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 3))) (fiveFiveTorsionCycle ℤ) = _
  rw [fiveFiveTorsionCycle, fiveFiveTorsionCycle, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases b with ⟨b₀, b₁, b₂⟩
  let c : RealizationCell (chessboardComplexLex 5 5) 2 :=
    ⟨⟨Finset.univ.image (fiveFiveOctaTuple b₀ b₁ b₂), fiveFiveOctaTuple_mem b₀ b₁ b₂⟩, by
      rw [Finset.card_image_of_injective _ (fiveFiveOctaTuple_strictMono b₀ b₁ b₂).injective,
        Finset.card_univ, Fintype.card_fin]⟩
  have hvemb : ⇑c.vertexEmbedding = fiveFiveOctaTuple b₀ b₁ b₂ :=
    vertexEmbedding_eq_of_strictMono (fiveFiveOctaTuple_strictMono b₀ b₁ b₂)
      (fiveFiveOctaTuple_mem b₀ b₁ b₂)
  change (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 3)))
      (((-1 : ℤ) ^ (b₀.val + b₁.val + b₂.val)) •
        TauCeti.OrderedSimplicialChain.tupleChain ℤ (fiveFiveOctaTuple b₀ b₁ b₂)) =
    ((-1 : ZMod 3) ^ (b₀.val + b₁.val + b₂.val)) •
      TauCeti.OrderedSimplicialChain.tupleChain (ZMod 3) (fiveFiveOctaTuple b₀ b₁ b₂)
  rw [← hvemb, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
    TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  congr 1
  change (((-1 : ℤ) ^ (b₀.val + b₁.val + b₂.val) : ℤ) : ZMod 3) = _
  push_cast; rfl

/-- Mod-$3$ non-vanishing of $H_2(|\Delta_{5, 5}|; \mathbb{Z}/3\mathbb{Z})$. -/
theorem not_isZero_singularHomology_two_chessboardComplex_five_five_zmod3 :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod 3)) 2).obj
      (ModuleCat.of (ZMod 3) (ZMod 3))).obj
        (TopCat.of (Realization (chessboardComplex 5 5)))) := by
  intro hz
  have hord : IsZero ((TauCeti.orderedSimplicialChainComplex
      (chessboardComplexLex 5 5) (ZMod 3)).homology 2) :=
    hz.of_iso (chessboardSingularHomologyIsoOrdered 5 5 (ZMod 3) 2).symm
  let cls := (chessboardComplexLex 5 5).cycleHomologyClass 2 (fiveFiveTorsionCycle (ZMod 3))
    (outBoundary_fiveFiveTorsionCycle (ZMod 3))
  have hcls0 : cls = 0 := by simpa using ConcreteCategory.congr_hom (hord.eq_of_src (𝟙 _) 0) cls
  obtain ⟨w, hw⟩ :=
    (cycleHomologyClass_eq_zero_iff (outBoundary_fiveFiveTorsionCycle (ZMod 3))).mp hcls0
  have h0 := congrArg fiveFiveCocycle hw
  rw [fiveFiveCocycle_boundary_eq_zero] at h0
  exact fiveFiveCocycle_torsionCycle_ne_zero h0.symm

/-- Integral $3$-torsion non-vanishing of $H_2(|\Delta_{5, 5}|; \mathbb{Z})$. -/
theorem not_isZero_singularHomology_two_chessboardComplex_five_five_int :
    ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Realization (chessboardComplex 5 5)))) := by
  intro hz
  have hord : IsZero ((TauCeti.orderedSimplicialChainComplex
      (chessboardComplexLex 5 5) ℤ).homology 2) :=
    hz.of_iso (chessboardSingularHomologyIsoOrdered 5 5 ℤ 2).symm
  let cls := (chessboardComplexLex 5 5).cycleHomologyClass 2 (fiveFiveTorsionCycle ℤ)
    (outBoundary_fiveFiveTorsionCycle ℤ)
  have hcls0 : cls = 0 := by simpa using ConcreteCategory.congr_hom (hord.eq_of_src (𝟙 _) 0) cls
  obtain ⟨w, hw⟩ := (cycleHomologyClass_eq_zero_iff (outBoundary_fiveFiveTorsionCycle ℤ)).mp hcls0
  have hmod3 := congrArg (Finsupp.mapRange (Int.cast : ℤ → ZMod 3) Int.cast_zero) hw
  rw [mapRange_intCast_zmod3_boundary, mapRange_intCast_zmod3_fiveFiveTorsionCycle] at hmod3
  have h0 := congrArg fiveFiveCocycle hmod3
  rw [fiveFiveCocycle_boundary_eq_zero] at h0
  exact fiveFiveCocycle_torsionCycle_ne_zero h0.symm

end FiveFive

/-! ### 3. Sharpness of `starPresDeg k` over $\mathbb{Z}$ for all $k \ge 4$ -/

private lemma not_isPresentedInDegreeLE_of_not_isZero_H2 {k n : ℕ} (hk : 3 ≤ k)
    (R : Type) [CommRing R] {N : ℕ} (hNn : N ≤ n + 1)
    (hH2 : ¬ IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization (chessboardComplex (n + 2) k))))) :
    ¬ (starConfigHomologyModule k R 1).IsPresentedInDegreeLE N := by
  rintro ⟨V, W, φ, ψ, _, _, hVN, hWN, hsurj, hexact⟩
  let ψK : FIOrderedModule.Hom (FIOrderedModule.freeModOfFB R k V) φ.ker.toFIOrderedModule :=
    { app := fun m ↦ (ψ.app m).codRestrict (φ.ker.carrier m) fun x ↦ by
        rw [FIOrderedModule.Hom.ker_carrier, ← hexact m]; exact ⟨x, rfl⟩
      naturality := fun g x ↦ Subtype.ext (ψ.naturality g x) }
  have hψK_surj : ∀ m, Function.Surjective (ψK.app m) := fun m ⟨y, hy⟩ ↦ by
    rw [FIOrderedModule.Hom.ker_carrier, ← hexact m] at hy
    obtain ⟨x, rfl⟩ := hy; exact ⟨x, Subtype.ext rfl⟩
  have hker_ne :
      LinearMap.ker (FIOrderedModule.stepInsertQuotMap (starConfigHomologyModule k R 1) n) ≠ ⊥ :=
    fun hbot ↦ hH2 ((ker_stepInsertQuotMap_eq_bot_iff_isZero_chessboard_H2 hk n R).mp hbot)
  exact FIOrderedModule.not_ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_ne_bot
    φ hsurj n (hWN (n + 2) (by omega)) hker_ne
    ((FIOrderedModule.isGeneratedInDegreeLE_of_freeModOfFB_surj ψK hψK_surj hVN).mono hNn)

/-- `H₁(F_•(Γ_4); ℤ)` cannot be presented as an `FI_{4,o}`-module in degree `≤ 5`
(sharpness of `starPresDeg 4 = 6`). -/
theorem not_starConfigHomologyOne_int_isPresentedInDegreeLE_five_of_four :
    ¬ (starConfigHomologyModule 4 ℤ 1).IsPresentedInDegreeLE 5 :=
  not_isPresentedInDegreeLE_of_not_isZero_H2 (n := 4) (by omega) ℤ le_rfl
    (not_isZero_singularHomology_two_chessboardComplex_six_four ℤ (by decide))

/-- `H₁(F_•(Γ_6); ℤ)` cannot be presented as an `FI_{6,o}`-module in degree `≤ 3`
(sharpness of `starPresDeg 6 = 4`). -/
theorem not_starConfigHomologyOne_int_isPresentedInDegreeLE_three_of_six :
    ¬ (starConfigHomologyModule 6 ℤ 1).IsPresentedInDegreeLE 3 :=
  not_isPresentedInDegreeLE_of_not_isZero_H2 (n := 2) (by omega) ℤ le_rfl
    (not_isZero_singularHomology_two_chessboardComplex_four_six ℤ (by decide))

/-- Because `H₂(|Δ_{5, 5}|; ℤ)` has nontrivial `3`-torsion, `H₁(F_•(Γ_5); ℤ)` cannot be presented
as an `FI_{5,o}`-module in degree `≤ 4` (so `starPresDeg 5 = 5` is sharp over `ℤ`). -/
theorem not_starConfigHomologyOne_int_isPresentedInDegreeLE_four_of_five :
    ¬ (starConfigHomologyModule 5 ℤ 1).IsPresentedInDegreeLE 4 :=
  not_isPresentedInDegreeLE_of_not_isZero_H2 (n := 3) (by omega) ℤ le_rfl
    not_isZero_singularHomology_two_chessboardComplex_five_five_int

/-- Over `ZMod 3`, `H₁(F_•(Γ_5); ZMod 3)` cannot be presented in degree `≤ 4`. -/
theorem not_starConfigHomologyOne_zmod3_isPresentedInDegreeLE_four_of_five :
    ¬ (starConfigHomologyModule 5 (ZMod 3) 1).IsPresentedInDegreeLE 4 :=
  not_isPresentedInDegreeLE_of_not_isZero_H2 (n := 3) (by omega) (ZMod 3) le_rfl
    not_isZero_singularHomology_two_chessboardComplex_five_five_zmod3

/-- Over `ℤ`, for every `k ≥ 4` and every `m : ℕ`, `H₁(F_•(Γ_k); ℤ)` is presented as an
`FI_{k,o}`-module in degree at most `m` if and only if `starPresDeg k ≤ m` (`6` for `k = 4`,
`5` for `k = 5`, `4` for `k = 6`, and `3` for `k ≥ 7`). -/
theorem starConfigHomologyOne_int_isPresentedInDegreeLE_iff_all {k : ℕ} (hk : 4 ≤ k) (m : ℕ) :
    (starConfigHomologyModule k ℤ 1).IsPresentedInDegreeLE m ↔ starPresDeg k ≤ m := by
  refine ⟨fun hpres ↦ ?_, fun hm ↦
    (starConfigHomologyModule_one_isPresentedInDegreeLE hk ℤ).mono hm⟩
  by_contra hlt; push Not at hlt
  by_cases hk4 : k = 4
  · subst hk4; rw [starPresDeg_four] at hlt
    exact not_starConfigHomologyOne_int_isPresentedInDegreeLE_five_of_four (hpres.mono (by omega))
  · by_cases hk5 : k = 5
    · subst hk5; rw [starPresDeg_five] at hlt
      exact not_starConfigHomologyOne_int_isPresentedInDegreeLE_four_of_five (hpres.mono (by omega))
    · by_cases hk6 : k = 6
      · subst hk6; rw [starPresDeg_six] at hlt
        exact not_starConfigHomologyOne_int_isPresentedInDegreeLE_three_of_six
          (hpres.mono (by omega))
      · exact (starConfigHomologyOne_int_isPresentedInDegreeLE_iff (by omega) m).mp hpres
          |> fun h3 ↦ by rw [starPresDeg_of_seven_le (by omega)] at hlt; omega

end StarGraphConfig

end Papers.arxiv_2401_13821
