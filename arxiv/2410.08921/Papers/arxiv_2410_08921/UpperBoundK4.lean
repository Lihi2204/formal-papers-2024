module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Bjarne Schülke, Shuaichao Wang,
   Haotian Yang, Yixiao Zhang, "Separating hypergraph Turán densities", arXiv:2410.08921,
   https://arxiv.org/abs/2410.08921, DOI: https://doi.org/10.1112/blms.70195. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08921.FlagCertificateK4

/-!
# Flag-Algebraic Sum-of-Squares Upper Bound on `π(K_4^{(3)})`

This module combines the `5`-vertex flag certificate from
`Papers.arxiv_2410_08921.FlagCertificateK4` with a fiberwise sum-of-squares lower bound over
`3`-vertex and `2`-vertex roots to establish the unconditional rational Turán density upper bound
`π(K_4^{(3)}) ≤ 3 / 5` under standard Lean axioms, and deduces the strict inequality
`π(K_4^{(3)}) < (31097 + 277 * √277) / 59248` used in the `k = 3` case of Theorem 1.3 in Liu,
Schülke, Wang, Yang, and Zhang (*Separating hypergraph Turán densities*, `arXiv:2410.08921`).

## Main declarations

- `Papers.arxiv_2410_08921.card_edges_le_of_not_embeds_complete_four`: finite-`n` edge-density
  bound `(#H.edges : ℝ) / n.choose 3 ≤ 3 / 5 + 53 / (64 * (n - 4))` for every `K_4^{(3)}`-free
  `3`-uniform hypergraph `H` on `Fin n` with `5 ≤ n`.
- `Papers.arxiv_2410_08921.singleTuranDensity_complete_three_four_le_three_fifths`:
  `singleTuranDensity (complete 3 (Fin 4)) ≤ 3 / 5`.
- `Papers.arxiv_2410_08921.singleTuranDensity_complete_three_four_lt`:
  `singleTuranDensity (complete 3 (Fin 4)) < (31097 + 277 * Real.sqrt 277) / 59248`.

## Source correspondence

- `main.tex` (`arXiv:2410.08921`), Section 3
  (, eq. `\eqref{EQ:upper-bound-K43-noflag}`): upper bound on
  `π(K_4^{(3)})` strictly below `(31097 + 277 * √277) / 59248`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2410_08921

section UpperBoundK4

private def snocEmb {k : ℕ} {V : Type*} (f : Fin k ↪ V) (v : V)
    (hv : ∀ i : Fin k, f i ≠ v) : Fin (k + 1) ↪ V where
  toFun := Fin.snoc (α := fun _ ↦ V) f v
  inj' := by
    intro i j hEq
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j' =>
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exact absurd hEq.symm (hv j')
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hEq
        exact absurd hEq (hv i')
      | cast j' =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hEq
        exact congrArg Fin.castSucc (f.injective hEq)

private lemma snocEmb_castSucc {k : ℕ} {V : Type*} (f : Fin k ↪ V) (v : V)
    (hv : ∀ i : Fin k, f i ≠ v) (i : Fin k) :
    snocEmb f v hv i.castSucc = f i :=
  Fin.snoc_castSucc (α := fun _ ↦ V) _ _ i

private lemma snocEmb_last {k : ℕ} {V : Type*} (f : Fin k ↪ V) (v : V)
    (hv : ∀ i : Fin k, f i ≠ v) :
    snocEmb f v hv (Fin.last k) = v :=
  Fin.snoc_last (α := fun _ ↦ V) _ _

private lemma not_mem_image_coe {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (f : Fin k ↪ V) (v : ↥(univ \ univ.image f)) (i : Fin k) : f i ≠ v.1 := by
  intro h
  exact (mem_sdiff.mp v.2).2 (mem_image.mpr ⟨i, mem_univ i, h⟩)

private def embSuccEquiv (k : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    (Fin (k + 1) ↪ V) ≃ Σ f : Fin k ↪ V, ↥(univ \ univ.image f) where
  toFun g := ⟨⟨fun i ↦ g i.castSucc, fun i j h ↦ Fin.castSucc_inj.mp (g.injective h)⟩,
    ⟨g (Fin.last k), mem_sdiff.mpr ⟨mem_univ _, by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro i hi; exact Fin.castSucc_ne_last i (g.injective hi)⟩⟩⟩
  invFun p := snocEmb p.1 p.2.1 (not_mem_image_coe p.1 p.2)
  left_inv g := by
    ext i
    cases i using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ ↦ V) _ _
    | cast j => exact Fin.snoc_castSucc (α := fun _ ↦ V) _ _ j
  right_inv p := by
    rcases p with ⟨f, v, hv⟩
    let hv0 := not_mem_image_coe f ⟨v, hv⟩
    have hpair : ∀ (f' : Fin k ↪ V) (v' : V) (hv' : v' ∈ univ \ univ.image f'),
        f' = f → v' = v →
        (⟨f', ⟨v', hv'⟩⟩ : Σ g : Fin k ↪ V, ↥(univ \ univ.image g)) = ⟨f, ⟨v, hv⟩⟩ := by
      rintro _ _ _ rfl rfl; rfl
    exact hpair _ _ _ (DFunLike.ext _ _ fun i ↦ snocEmb_castSucc f v hv0 i)
      (snocEmb_last f v hv0)

private lemma card_fin_embedding (V : Type*) [Fintype V] :
    ∀ k : ℕ, Fintype.card (Fin k ↪ V) = (Fintype.card V).descFactorial k
  | 0 => by simp
  | k + 1 => by
    classical
    rw [Fintype.card_congr (embSuccEquiv k V), Fintype.card_sigma]
    have hsub : ∀ f : Fin k ↪ V, Fintype.card ↥(univ \ univ.image f) = Fintype.card V - k := by
      intro f
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ,
        card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
    simp only [hsub, sum_const, card_univ, smul_eq_mul, card_fin_embedding V k,
      Nat.descFactorial_succ, mul_comm]

private lemma sum_emb_succ {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : (Fin (k + 1) ↪ V) → ℤ) :
    (∑ g : Fin (k + 1) ↪ V, G g) =
      ∑ f : Fin k ↪ V, ∑ v ∈ (univ \ univ.image f).attach,
        G (snocEmb f v.1 (not_mem_image_coe f v)) := by
  rw [← Fintype.sum_equiv (embSuccEquiv k V).symm _ G (fun _ ↦ rfl), Fintype.sum_sigma]
  rfl

private lemma sum_erase_mul_eq_sq_sub {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℤ) :
    (∑ u ∈ S, ∑ v ∈ S.erase u, g u * g v) = (∑ u ∈ S, g u) ^ 2 - ∑ u ∈ S, g u ^ 2 := by
  have h1 : ∀ u ∈ S, (∑ v ∈ S.erase u, g u * g v) = g u * (∑ v ∈ S, g v) - g u ^ 2 := by
    intro u hu
    rw [← mul_sum, sum_erase_eq_sub hu, mul_sub, sq]
  rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul, sq]

private lemma sum_emb3_edge_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    (∑ f : Fin 3 ↪ V, if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then (1 : ℤ) else 0) =
      6 * (#H.edges : ℤ) := by
  have himg_eq : ∀ f : Fin 3 ↪ V, ({f 0, f 1, f 2} : Finset V) = univ.image f := by
    intro f; ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  simp_rw [himg_eq]
  let S₃ : Finset (Fin 3 ↪ V) :=
    (univ : Finset (Fin 3 ↪ V)).filter fun f ↦ univ.image f ∈ H.edges
  have hboole : (∑ f : Fin 3 ↪ V, if univ.image f ∈ H.edges then (1 : ℤ) else 0) =
      (S₃.card : ℤ) := by
    simp [S₃, Finset.sum_boole]
  rw [hboole]
  norm_cast
  rw [card_eq_sum_card_fiberwise
    (s := S₃) (f := fun f : Fin 3 ↪ V ↦ univ.image f) (t := H.edges)
    (fun f hf ↦ (mem_filter.mp hf).2)]
  have hfib : ∀ e ∈ H.edges, (S₃.filter fun f : Fin 3 ↪ V ↦ univ.image f = e).card = 6 := by
    intro e he
    have he3 : e.card = 3 := H.edge_card e he
    have hbij : (univ : Finset (Fin 3 ↪ ↥e)).card =
        (S₃.filter fun f : Fin 3 ↪ V ↦ univ.image f = e).card := by
      refine card_bij (fun g _ ↦ ⟨fun i ↦ (g i).1, fun i j h ↦ g.injective (Subtype.ext h)⟩)
        ?_ ?_ ?_
      · intro g _
        have hinj : Function.Injective (fun i : Fin 3 ↦ (g i).1) :=
          fun i j h ↦ g.injective (Subtype.ext h)
        have hsub : univ.image (fun i : Fin 3 ↦ (g i).1) ⊆ e := by
          intro v hv
          rcases mem_image.mp hv with ⟨i, _, rfl⟩
          exact (g i).2
        have hcard : (univ.image (fun i : Fin 3 ↦ (g i).1)).card = e.card := by
          rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, he3]
        have himg : univ.image (fun i : Fin 3 ↦ (g i).1) = e :=
          eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, himg.symm ▸ he⟩, himg⟩
      · intro g₁ _ g₂ _ hEq
        ext i
        exact congrFun (congrArg DFunLike.coe hEq) i
      · intro f hf
        have hf_img : univ.image f = e := (mem_filter.mp hf).2
        refine ⟨⟨fun i ↦ ⟨f i, hf_img ▸ mem_image_of_mem f (mem_univ i)⟩,
          fun i j h ↦ f.injective (congrArg Subtype.val h)⟩, mem_univ _, ?_⟩
        ext i
        rfl
    rw [← hbij, card_univ, card_fin_embedding, Fintype.card_coe, he3]
    decide
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

private lemma sum_term5H_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (hn : 5 ≤ Fintype.card V) :
    384 * (#H.edges : ℤ) * ((Fintype.card V : ℤ) - 3) * ((Fintype.card V : ℤ) - 4) -
      53 * (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) *
        ((Fintype.card V : ℤ) - 2) * ((Fintype.card V : ℤ) - 3) ≤
      ∑ f : Fin 5 ↪ V, term5H H f := by
  set n := Fintype.card V
  simp_rw [term5H_apply]
  rw [sum_add_distrib, sum_add_distrib]
  -- 1. Edge indicator sum
  have hedge_sum :
      (∑ f : Fin 5 ↪ V, if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then (64 : ℤ) else 0) =
      384 * (#H.edges : ℤ) * ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
    rw [sum_emb_succ]
    have h4 : ∀ f₄ : Fin 4 ↪ V,
        (∑ v ∈ (univ \ univ.image f₄).attach,
          if ({snocEmb f₄ v.1 (not_mem_image_coe f₄ v) 0,
               snocEmb f₄ v.1 (not_mem_image_coe f₄ v) 1,
               snocEmb f₄ v.1 (not_mem_image_coe f₄ v) 2} : Finset V) ∈ H.edges then
            (64 : ℤ) else 0) =
        ((n : ℤ) - 4) * (if ({f₄ 0, f₄ 1, f₄ 2} : Finset V) ∈ H.edges then 64 else 0) := by
      intro f₄
      have h0 : ∀ v : ↥(univ \ univ.image f₄),
          snocEmb f₄ v.1 (not_mem_image_coe f₄ v) 0 = f₄ 0 :=
        fun v ↦ snocEmb_castSucc f₄ v.1 (not_mem_image_coe f₄ v) 0
      have h1 : ∀ v : ↥(univ \ univ.image f₄),
          snocEmb f₄ v.1 (not_mem_image_coe f₄ v) 1 = f₄ 1 :=
        fun v ↦ snocEmb_castSucc f₄ v.1 (not_mem_image_coe f₄ v) 1
      have h2 : ∀ v : ↥(univ \ univ.image f₄),
          snocEmb f₄ v.1 (not_mem_image_coe f₄ v) 2 = f₄ 2 :=
        fun v ↦ snocEmb_castSucc f₄ v.1 (not_mem_image_coe f₄ v) 2
      simp_rw [h0, h1, h2]
      rw [sum_const, card_attach, card_sdiff_of_subset (subset_univ _), card_univ,
        card_image_of_injective _ f₄.injective, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := Nat.cast_sub (by omega)
      rw [hn4]
    simp_rw [h4]
    rw [← mul_sum, sum_emb_succ]
    have h3 : ∀ f₃ : Fin 3 ↪ V,
        (∑ u ∈ (univ \ univ.image f₃).attach,
          if ({snocEmb f₃ u.1 (not_mem_image_coe f₃ u) 0,
               snocEmb f₃ u.1 (not_mem_image_coe f₃ u) 1,
               snocEmb f₃ u.1 (not_mem_image_coe f₃ u) 2} : Finset V) ∈ H.edges then
            (64 : ℤ) else 0) =
        ((n : ℤ) - 3) * (if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then 64 else 0) := by
      intro f₃
      have h0 : ∀ u : ↥(univ \ univ.image f₃),
          snocEmb f₃ u.1 (not_mem_image_coe f₃ u) 0 = f₃ 0 :=
        fun u ↦ snocEmb_castSucc f₃ u.1 (not_mem_image_coe f₃ u) 0
      have h1 : ∀ u : ↥(univ \ univ.image f₃),
          snocEmb f₃ u.1 (not_mem_image_coe f₃ u) 1 = f₃ 1 :=
        fun u ↦ snocEmb_castSucc f₃ u.1 (not_mem_image_coe f₃ u) 1
      have h2 : ∀ u : ↥(univ \ univ.image f₃),
          snocEmb f₃ u.1 (not_mem_image_coe f₃ u) 2 = f₃ 2 :=
        fun u ↦ snocEmb_castSucc f₃ u.1 (not_mem_image_coe f₃ u) 2
      simp_rw [h0, h1, h2]
      rw [sum_const, card_attach, card_sdiff_of_subset (subset_univ _), card_univ,
        card_image_of_injective _ f₃.injective, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := Nat.cast_sub (by omega)
      rw [hn3]
    simp_rw [h3]
    rw [← mul_sum]
    have h64 : (∑ f₃ : Fin 3 ↪ V,
        if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then (64 : ℤ) else 0) =
        64 * ∑ f₃ : Fin 3 ↪ V,
          if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then (1 : ℤ) else 0 := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
    rw [h64, sum_emb3_edge_indicator]
    ring
  -- 2. Triple-root sum-of-squares + diagonal bound
  have htriple_ge :
      -49 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) ≤
      ∑ f : Fin 5 ↪ V,
        (if ({f 0, f 1, f 2} : Finset V) ∈ H.edges then
          vecA1 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
            vecA1 (linkPattern H (f 0) (f 1) (f 2) (f 4)) +
          vecA2 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
            vecA2 (linkPattern H (f 0) (f 1) (f 2) (f 4))
        else
          vecB1 (linkPattern H (f 0) (f 1) (f 2) (f 3)) *
            vecB1 (linkPattern H (f 0) (f 1) (f 2) (f 4))) := by
    rw [sum_emb_succ, sum_emb_succ]
    have hinner : ∀ f₃ : Fin 3 ↪ V,
        -49 * ((n : ℤ) - 3) ≤
        ∑ u ∈ (univ \ univ.image f₃).attach,
          ∑ v ∈ (univ \ univ.image (snocEmb f₃ u.1 (not_mem_image_coe f₃ u))).attach,
            let f₅ := snocEmb (snocEmb f₃ u.1 (not_mem_image_coe f₃ u)) v.1
              (not_mem_image_coe _ v)
            (if ({f₅ 0, f₅ 1, f₅ 2} : Finset V) ∈ H.edges then
              vecA1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
                vecA1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4)) +
              vecA2 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
                vecA2 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4))
            else
              vecB1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
                vecB1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4))) := by
      intro f₃
      let S₃ : Finset V := univ \ univ.image f₃
      have hS₃_card : (S₃.card : ℤ) = (n : ℤ) - 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ,
          card_image_of_injective _ f₃.injective, card_univ, Fintype.card_fin]
        exact Nat.cast_sub (by omega)
      have himg_snoc : ∀ u : ↥S₃,
          univ \ univ.image (snocEmb f₃ u.1 (not_mem_image_coe f₃ u)) = S₃.erase u.1 := by
        intro u
        ext w; simp only [S₃, mem_sdiff, mem_univ, true_and, mem_erase, mem_image, not_exists]
        refine ⟨fun hw ↦ ⟨fun hwu ↦ hw (Fin.last 3) (by rw [snocEmb_last, hwu]),
          fun i hi ↦ hw i.castSucc (by rw [snocEmb_castSucc, hi])⟩,
          fun ⟨hwu, hw⟩ i hi ↦ ?_⟩
        cases i using Fin.lastCases with
        | last => rw [snocEmb_last] at hi; exact hwu hi.symm
        | cast j => rw [snocEmb_castSucc] at hi; exact hw j hi
      have hval : ∀ (u : ↥S₃)
          (v : ↥(univ \ univ.image (snocEmb f₃ u.1 (not_mem_image_coe f₃ u)))),
          let f₅ := snocEmb (snocEmb f₃ u.1 (not_mem_image_coe f₃ u)) v.1
            (not_mem_image_coe _ v)
          (if ({f₅ 0, f₅ 1, f₅ 2} : Finset V) ∈ H.edges then
            vecA1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
              vecA1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4)) +
            vecA2 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
              vecA2 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4))
          else
            vecB1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
              vecB1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4))) =
          (if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then
            vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
              vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1) +
            vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
              vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1)
          else
            vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
              vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1)) := by
        intro u v
        dsimp only
        let f₄ := snocEmb f₃ u.1 (not_mem_image_coe f₃ u)
        let f₅ := snocEmb f₄ v.1 (not_mem_image_coe f₄ v)
        have c0 : f₅ 0 = f₃ 0 := by
          change f₅ (0 : Fin 4).castSucc = f₃ 0
          rw [snocEmb_castSucc]; exact snocEmb_castSucc f₃ u.1 _ 0
        have c1 : f₅ 1 = f₃ 1 := by
          change f₅ (1 : Fin 4).castSucc = f₃ 1
          rw [snocEmb_castSucc]; exact snocEmb_castSucc f₃ u.1 _ 1
        have c2 : f₅ 2 = f₃ 2 := by
          change f₅ (2 : Fin 4).castSucc = f₃ 2
          rw [snocEmb_castSucc]; exact snocEmb_castSucc f₃ u.1 _ 2
        have c3 : f₅ 3 = u.1 := by
          change f₅ (Fin.last 3).castSucc = u.1
          rw [snocEmb_castSucc]; exact snocEmb_last f₃ u.1 _
        have c4 : f₅ 4 = v.1 := snocEmb_last f₄ v.1 _
        change (if ({f₅ 0, f₅ 1, f₅ 2} : Finset V) ∈ H.edges then
            vecA1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
              vecA1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4)) +
            vecA2 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
              vecA2 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4))
          else
            vecB1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3)) *
              vecB1 (linkPattern H (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 4))) = _
        rw [c0, c1, c2, c3, c4]
      simp_rw [hval]
      have hstrip :
          (∑ u ∈ S₃.attach,
            ∑ v ∈ (univ \ univ.image (snocEmb f₃ u.1 (not_mem_image_coe f₃ u))).attach,
              (if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then
                vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1) +
                vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1)
              else
                vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1))) =
          ∑ u ∈ S₃, ∑ v ∈ S₃.erase u,
            (if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then
              vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) *
                vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v) +
              vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) *
                vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v)
            else
              vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) *
                vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v)) := by
        have hstep1 : ∀ u : ↥S₃,
            (∑ v ∈ (univ \ univ.image (snocEmb f₃ u.1 (not_mem_image_coe f₃ u))).attach,
              (if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then
                vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1) +
                vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1)
              else
                vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v.1))) =
            ∑ v ∈ S₃.erase u.1,
              (if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then
                vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v) +
                vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v)
              else
                vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                  vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v)) := by
          intro u
          rw [Finset.sum_attach (univ \ univ.image (snocEmb f₃ u.1 (not_mem_image_coe f₃ u)))
            (fun v ↦ if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then
              vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v) +
              vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v)
            else
              vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u.1) *
                vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v))]
          rw [himg_snoc u]
        simp_rw [hstep1]
        exact Finset.sum_attach S₃ (fun u ↦ ∑ v ∈ S₃.erase u,
          if ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges then
            vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) *
              vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v) +
            vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) *
              vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v)
          else
            vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) *
              vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) v))
      rw [hstrip]
      by_cases he : ({f₃ 0, f₃ 1, f₃ 2} : Finset V) ∈ H.edges
      · simp only [he, ↓reduceIte]
        simp_rw [sum_add_distrib]
        rw [sum_erase_mul_eq_sq_sub, sum_erase_mul_eq_sq_sub]
        have hdiag : (∑ u ∈ S₃, vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) ^ 2) +
            (∑ u ∈ S₃, vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) ^ 2) ≤
            49 * ((n : ℤ) - 3) := by
          rw [← sum_add_distrib]
          calc ∑ u ∈ S₃, (vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) ^ 2 +
                  vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) ^ 2)
              ≤ ∑ _u ∈ S₃, (49 : ℤ) := sum_le_sum fun u _ ↦ vecA1_sq_add_vecA2_sq_le _
            _ = 49 * ((n : ℤ) - 3) := by rw [sum_const, nsmul_eq_mul, hS₃_card, mul_comm]
        have hsq1 : (0 : ℤ) ≤ (∑ u ∈ S₃, vecA1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u)) ^ 2 :=
          sq_nonneg _
        have hsq2 : (0 : ℤ) ≤ (∑ u ∈ S₃, vecA2 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u)) ^ 2 :=
          sq_nonneg _
        omega
      · simp only [he, ↓reduceIte]
        rw [sum_erase_mul_eq_sq_sub]
        have hdiag : (∑ u ∈ S₃, vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) ^ 2) ≤
            49 * ((n : ℤ) - 3) := by
          calc ∑ u ∈ S₃, vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u) ^ 2
              ≤ ∑ _u ∈ S₃, (49 : ℤ) := sum_le_sum fun u _ ↦ vecB1_sq_le _
            _ = 49 * ((n : ℤ) - 3) := by rw [sum_const, nsmul_eq_mul, hS₃_card, mul_comm]
        have hsq1 : (0 : ℤ) ≤ (∑ u ∈ S₃, vecB1 (linkPattern H (f₃ 0) (f₃ 1) (f₃ 2) u)) ^ 2 :=
          sq_nonneg _
        omega
    calc -49 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)
        = ∑ _f₃ : Fin 3 ↪ V, (-49 * ((n : ℤ) - 3)) := by
          rw [sum_const, card_univ, card_fin_embedding, Nat.descFactorial_succ,
            Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
            Nat.sub_zero, mul_one]
          have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
          have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := Nat.cast_sub (by omega)
          rw [nsmul_eq_mul]; push_cast; rw [hn1, hn2]; ring
      _ ≤ _ := sum_le_sum fun f₃ _ ↦ hinner f₃
  -- 3. Pair-root sum-of-squares + diagonal bound
  have hpair_ge :
      -4 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) ≤
      ∑ f : Fin 5 ↪ V,
        vecD1 (decide (({f 0, f 1, f 3} : Finset V) ∈ H.edges)) *
          vecD1 (decide (({f 0, f 1, f 4} : Finset V) ∈ H.edges)) := by
    let sw : Fin 5 ≃ Fin 5 := Equiv.swap 2 4
    let Φ : (Fin 5 ↪ V) ≃ (Fin 5 ↪ V) :=
      { toFun := fun f ↦ sw.toEmbedding.trans f
        invFun := fun f ↦ sw.symm.toEmbedding.trans f
        left_inv := fun f ↦ by ext i; simp
        right_inv := fun f ↦ by ext i; simp }
    rw [← Fintype.sum_equiv Φ _ _ (fun _ ↦ rfl)]
    have hrew_pair : ∀ f : Fin 5 ↪ V,
        vecD1 (decide (({(Φ f) 0, (Φ f) 1, (Φ f) 3} : Finset V) ∈ H.edges)) *
          vecD1 (decide (({(Φ f) 0, (Φ f) 1, (Φ f) 4} : Finset V) ∈ H.edges)) =
        vecD1 (decide (({f 0, f 1, f 3} : Finset V) ∈ H.edges)) *
          vecD1 (decide (({f 0, f 1, f 2} : Finset V) ∈ H.edges)) := by
      intro f
      have s0 : (Φ f) 0 = f 0 := congrArg f (by decide : sw 0 = 0)
      have s1 : (Φ f) 1 = f 1 := congrArg f (by decide : sw 1 = 1)
      have s3 : (Φ f) 3 = f 3 := congrArg f (by decide : sw 3 = 3)
      have s4 : (Φ f) 4 = f 2 := congrArg f (by decide : sw 4 = 2)
      rw [s0, s1, s3, s4]
    simp_rw [hrew_pair]
    rw [sum_emb_succ]
    have h4 : ∀ f₄ : Fin 4 ↪ V,
        (∑ z ∈ (univ \ univ.image f₄).attach,
          vecD1 (decide (({snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 0,
                            snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 1,
                            snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 3} : Finset V) ∈ H.edges)) *
          vecD1 (decide (({snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 0,
                            snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 1,
                            snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 2} : Finset V) ∈ H.edges))) =
        ((n : ℤ) - 4) *
          (vecD1 (decide (({f₄ 0, f₄ 1, f₄ 2} : Finset V) ∈ H.edges)) *
           vecD1 (decide (({f₄ 0, f₄ 1, f₄ 3} : Finset V) ∈ H.edges))) := by
      intro f₄
      have c0 : ∀ z : ↥(univ \ univ.image f₄),
          snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 0 = f₄ 0 :=
        fun z ↦ snocEmb_castSucc f₄ z.1 (not_mem_image_coe f₄ z) 0
      have c1 : ∀ z : ↥(univ \ univ.image f₄),
          snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 1 = f₄ 1 :=
        fun z ↦ snocEmb_castSucc f₄ z.1 (not_mem_image_coe f₄ z) 1
      have c2 : ∀ z : ↥(univ \ univ.image f₄),
          snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 2 = f₄ 2 :=
        fun z ↦ snocEmb_castSucc f₄ z.1 (not_mem_image_coe f₄ z) 2
      have c3 : ∀ z : ↥(univ \ univ.image f₄),
          snocEmb f₄ z.1 (not_mem_image_coe f₄ z) 3 = f₄ 3 :=
        fun z ↦ snocEmb_castSucc f₄ z.1 (not_mem_image_coe f₄ z) 3
      simp_rw [c0, c1, c2, c3]
      rw [sum_const, card_attach, card_sdiff_of_subset (subset_univ _), card_univ,
        card_image_of_injective _ f₄.injective, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_comm (vecD1 _)]
      have hn4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := Nat.cast_sub (by omega)
      rw [hn4]
    simp_rw [h4]
    rw [← mul_sum, sum_emb_succ, sum_emb_succ]
    have hinner2 : ∀ f₂ : Fin 2 ↪ V,
        -4 * ((n : ℤ) - 2) ≤
        ∑ u ∈ (univ \ univ.image f₂).attach,
          ∑ v ∈ (univ \ univ.image (snocEmb f₂ u.1 (not_mem_image_coe f₂ u))).attach,
            let f₄ := snocEmb (snocEmb f₂ u.1 (not_mem_image_coe f₂ u)) v.1
              (not_mem_image_coe _ v)
            vecD1 (decide (({f₄ 0, f₄ 1, f₄ 2} : Finset V) ∈ H.edges)) *
            vecD1 (decide (({f₄ 0, f₄ 1, f₄ 3} : Finset V) ∈ H.edges)) := by
      intro f₂
      let S₂ : Finset V := univ \ univ.image f₂
      have hS₂_card : (S₂.card : ℤ) = (n : ℤ) - 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ,
          card_image_of_injective _ f₂.injective, card_univ, Fintype.card_fin]
        exact Nat.cast_sub (by omega)
      have himg_snoc : ∀ u : ↥S₂,
          univ \ univ.image (snocEmb f₂ u.1 (not_mem_image_coe f₂ u)) = S₂.erase u.1 := by
        intro u
        ext w; simp only [S₂, mem_sdiff, mem_univ, true_and, mem_erase, mem_image, not_exists]
        refine ⟨fun hw ↦ ⟨fun hwu ↦ hw (Fin.last 2) (by rw [snocEmb_last, hwu]),
          fun i hi ↦ hw i.castSucc (by rw [snocEmb_castSucc, hi])⟩,
          fun ⟨hwu, hw⟩ i hi ↦ ?_⟩
        cases i using Fin.lastCases with
        | last => rw [snocEmb_last] at hi; exact hwu hi.symm
        | cast j => rw [snocEmb_castSucc] at hi; exact hw j hi
      have hval : ∀ (u : ↥S₂)
          (v : ↥(univ \ univ.image (snocEmb f₂ u.1 (not_mem_image_coe f₂ u)))),
          let f₄ := snocEmb (snocEmb f₂ u.1 (not_mem_image_coe f₂ u)) v.1
            (not_mem_image_coe _ v)
          vecD1 (decide (({f₄ 0, f₄ 1, f₄ 2} : Finset V) ∈ H.edges)) *
          vecD1 (decide (({f₄ 0, f₄ 1, f₄ 3} : Finset V) ∈ H.edges)) =
          vecD1 (decide (({f₂ 0, f₂ 1, u.1} : Finset V) ∈ H.edges)) *
          vecD1 (decide (({f₂ 0, f₂ 1, v.1} : Finset V) ∈ H.edges)) := by
        intro u v
        dsimp only
        let f₃ := snocEmb f₂ u.1 (not_mem_image_coe f₂ u)
        let f₄ := snocEmb f₃ v.1 (not_mem_image_coe f₃ v)
        have c0 : f₄ 0 = f₂ 0 := by
          change f₄ (0 : Fin 3).castSucc = f₂ 0
          rw [snocEmb_castSucc]; exact snocEmb_castSucc f₂ u.1 _ 0
        have c1 : f₄ 1 = f₂ 1 := by
          change f₄ (1 : Fin 3).castSucc = f₂ 1
          rw [snocEmb_castSucc]; exact snocEmb_castSucc f₂ u.1 _ 1
        have c2 : f₄ 2 = u.1 := by
          change f₄ (Fin.last 2).castSucc = u.1
          rw [snocEmb_castSucc]; exact snocEmb_last f₂ u.1 _
        have c3 : f₄ 3 = v.1 := snocEmb_last f₃ v.1 _
        change vecD1 (decide (({f₄ 0, f₄ 1, f₄ 2} : Finset V) ∈ H.edges)) *
          vecD1 (decide (({f₄ 0, f₄ 1, f₄ 3} : Finset V) ∈ H.edges)) = _
        rw [c0, c1, c2, c3]
      simp_rw [hval]
      have hstrip :
          (∑ u ∈ S₂.attach,
            ∑ v ∈ (univ \ univ.image (snocEmb f₂ u.1 (not_mem_image_coe f₂ u))).attach,
              vecD1 (decide (({f₂ 0, f₂ 1, u.1} : Finset V) ∈ H.edges)) *
              vecD1 (decide (({f₂ 0, f₂ 1, v.1} : Finset V) ∈ H.edges))) =
          ∑ u ∈ S₂, ∑ v ∈ S₂.erase u,
            vecD1 (decide (({f₂ 0, f₂ 1, u} : Finset V) ∈ H.edges)) *
            vecD1 (decide (({f₂ 0, f₂ 1, v} : Finset V) ∈ H.edges)) := by
        have hstep1 : ∀ u : ↥S₂,
            (∑ v ∈ (univ \ univ.image (snocEmb f₂ u.1 (not_mem_image_coe f₂ u))).attach,
              vecD1 (decide (({f₂ 0, f₂ 1, u.1} : Finset V) ∈ H.edges)) *
              vecD1 (decide (({f₂ 0, f₂ 1, v.1} : Finset V) ∈ H.edges))) =
            ∑ v ∈ S₂.erase u.1,
              vecD1 (decide (({f₂ 0, f₂ 1, u.1} : Finset V) ∈ H.edges)) *
              vecD1 (decide (({f₂ 0, f₂ 1, v} : Finset V) ∈ H.edges)) := by
          intro u
          rw [Finset.sum_attach (univ \ univ.image (snocEmb f₂ u.1 (not_mem_image_coe f₂ u)))
            (fun v ↦ vecD1 (decide (({f₂ 0, f₂ 1, u.1} : Finset V) ∈ H.edges)) *
              vecD1 (decide (({f₂ 0, f₂ 1, v} : Finset V) ∈ H.edges)))]
          rw [himg_snoc u]
        simp_rw [hstep1]
        exact Finset.sum_attach S₂ (fun u ↦ ∑ v ∈ S₂.erase u,
          vecD1 (decide (({f₂ 0, f₂ 1, u} : Finset V) ∈ H.edges)) *
            vecD1 (decide (({f₂ 0, f₂ 1, v} : Finset V) ∈ H.edges)))
      rw [hstrip, sum_erase_mul_eq_sq_sub]
      have hdiag : (∑ u ∈ S₂, vecD1 (decide (({f₂ 0, f₂ 1, u} : Finset V) ∈ H.edges)) ^ 2) ≤
          4 * ((n : ℤ) - 2) := by
        calc ∑ u ∈ S₂, vecD1 (decide (({f₂ 0, f₂ 1, u} : Finset V) ∈ H.edges)) ^ 2
            ≤ ∑ _u ∈ S₂, (4 : ℤ) := sum_le_sum fun u _ ↦ vecD1_sq_le _
          _ = 4 * ((n : ℤ) - 2) := by rw [sum_const, nsmul_eq_mul, hS₂_card, mul_comm]
      have hsq : (0 : ℤ) ≤
          (∑ u ∈ S₂, vecD1 (decide (({f₂ 0, f₂ 1, u} : Finset V) ∈ H.edges))) ^ 2 := sq_nonneg _
      omega
    have hsum2 :
        -4 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) ≤
        ∑ f₂ : Fin 2 ↪ V, ∑ u ∈ (univ \ univ.image f₂).attach,
          ∑ v ∈ (univ \ univ.image (snocEmb f₂ u.1 (not_mem_image_coe f₂ u))).attach,
            let f₄ := snocEmb (snocEmb f₂ u.1 (not_mem_image_coe f₂ u)) v.1
              (not_mem_image_coe _ v)
            vecD1 (decide (({f₄ 0, f₄ 1, f₄ 2} : Finset V) ∈ H.edges)) *
            vecD1 (decide (({f₄ 0, f₄ 1, f₄ 3} : Finset V) ∈ H.edges)) := by
      calc -4 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2)
          = ∑ _f₂ : Fin 2 ↪ V, (-4 * ((n : ℤ) - 2)) := by
            rw [sum_const, card_univ, card_fin_embedding, Nat.descFactorial_succ,
              Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
            have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
            rw [nsmul_eq_mul]; push_cast; rw [hn1]; ring
        _ ≤ _ := sum_le_sum fun f₂ _ ↦ hinner2 f₂
    have hn4_nonneg : (0 : ℤ) ≤ (n : ℤ) - 4 := by omega
    have hmul := mul_le_mul_of_nonneg_left hsum2 hn4_nonneg
    have hle43 :
        -4 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) ≤
        ((n : ℤ) - 4) * (-4 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2)) := by
      have hpos : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
        have : (0 : ℤ) ≤ (n : ℤ) := by omega
        have : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
        have : (0 : ℤ) ≤ (n : ℤ) - 2 := by omega
        positivity
      nlinarith
    exact hle43.trans hmul
  calc 384 * (#H.edges : ℤ) * ((n : ℤ) - 3) * ((n : ℤ) - 4) -
        53 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)
      = 384 * (#H.edges : ℤ) * ((n : ℤ) - 3) * ((n : ℤ) - 4) +
          (-49 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)) +
          (-4 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)) := by ring
    _ ≤ _ := add_le_add (add_le_add (le_of_eq hedge_sum.symm) htriple_ge) hpair_ge

/-- **Finite-`n` sum-of-squares edge-density bound for `K_4^{(3)}`-free `3`-graphs**:
for every `5 ≤ n` and every `K_4^{(3)}`-free `3`-uniform hypergraph `H` on `Fin n`,
`(#H.edges : ℝ) / n.choose 3 ≤ 3 / 5 + 53 / (64 * (n - 4))`. -/
theorem card_edges_le_of_not_embeds_complete_four {n : ℕ} (hn : 5 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (hfree : ¬ (complete 3 (Fin 4)).Embeds H) :
    (#H.edges : ℝ) / (n.choose 3 : ℝ) ≤ 3 / 5 + 53 / (64 * ((n : ℝ) - 4)) := by
  have hub := sum_term5Mask_le hfree
  have hlb := sum_term5H_ge H (by rw [Fintype.card_fin]; exact hn)
  rw [card_fin_embedding] at hub
  simp only [Fintype.card_fin] at hub hlb
  have hdesc5 : ((n.descFactorial 5 : ℕ) : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
      Nat.sub_zero, mul_one]
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [h1, h2, h3, h4]; ring
  rw [hdesc5] at hub
  have hcomb : 60 * (384 * (#H.edges : ℤ) * ((n : ℤ) - 3) * ((n : ℤ) - 4) -
      53 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)) ≤
      2304 * ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4)) := by
    linarith
  have hcombR : (60 : ℝ) * (384 * (#H.edges : ℝ) * ((n : ℝ) - 3) * ((n : ℝ) - 4) -
      53 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) ≤
      2304 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4)) := by
    exact_mod_cast hcomb
  have hchoose : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have hnat : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdesc
      have hfac : Nat.factorial 3 = 6 := by decide
      rw [hfac] at hdesc
      calc n.choose 3 * 6 = 6 * n.choose 3 := mul_comm _ _
        _ = (n - 2) * ((n - 1) * n) := hdesc.symm
        _ = n * (n - 1) * (n - 2) := by ring
    have hreal : (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have hcast : ((n.choose 3 * 6 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [h1, h2] at hcast
      exact hcast
    linarith
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hn4_pos : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  have hch_pos : (0 : ℝ) < (n.choose 3 : ℝ) := by rw [hchoose]; positivity
  rw [div_le_iff₀ hch_pos, hchoose]
  have hstep : 60 * 384 * (#H.edges : ℝ) * (((n : ℝ) - 3) * ((n : ℝ) - 4)) ≤
      (2304 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) +
       60 * 53 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * ((n : ℝ) - 3) := by
    nlinarith
  have hstep2 : 60 * 384 * (#H.edges : ℝ) * ((n : ℝ) - 4) ≤
      2304 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) +
      60 * 53 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    nlinarith
  have hdiv : (#H.edges : ℝ) ≤
      (3 / 5 + 53 / (64 * ((n : ℝ) - 4))) *
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) := by
    have hne : (64 * ((n : ℝ) - 4)) ≠ 0 := by positivity
    field_simp [hne]
    linarith
  exact hdiv

/-- **Sum-of-squares upper bound on `π(K_4^{(3)})`**:
`π(K_4^{(3)}) ≤ 3 / 5`. -/
theorem singleTuranDensity_complete_three_four_le_three_fifths :
    singleTuranDensity (complete 3 (Fin 4)) ≤ 3 / 5 := by
  have hlim1 := tendsto_singleTuranNumber_div_choose (complete 3 (Fin 4))
  have hlim_err : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) / 5 + 53 / (64 * ((n : ℝ) - 4)))
      Filter.atTop (nhds (3 / 5)) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) - 4) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-4 : ℝ) tendsto_natCast_atTop_atTop
    have hmul : Filter.Tendsto (fun n : ℕ ↦ 64 * ((n : ℝ) - 4)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 64) hsub
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 53 / (64 * ((n : ℝ) - 4)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hmul
    simpa using tendsto_const_nhds.add hinv
  refine le_of_tendsto_of_tendsto hlim1 hlim_err ?_
  filter_upwards [Filter.eventually_ge_atTop 5] with n hn
  have hnot_empty : ¬ (complete 3 (Fin 4)).Embeds (empty 3 (Fin n)) := by
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hedge := (isHom_iff.mp (isEmbed_iff.mp hf).2) ({0, 1, 2} : Finset (Fin 4))
      (mem_edges_complete.mpr (by decide))
    rw [edges_empty] at hedge
    exact notMem_empty _ hedge
  rcases exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty with
    ⟨H, hfree, hcard⟩
  have hle := card_edges_le_of_not_embeds_complete_four hn hfree
  rwa [hcard] at hle

/-- **Strict upper bound separating `π(K_4^{(3)})` from `(31097 + 277 * √277) / 59248`**:
`π(K_4^{(3)}) < (31097 + 277 * √277) / 59248`. -/
theorem singleTuranDensity_complete_three_four_lt :
    singleTuranDensity (complete 3 (Fin 4)) <
      (31097 + 277 * Real.sqrt 277) / 59248 := by
  refine singleTuranDensity_complete_three_four_le_three_fifths.trans_lt ?_
  have hsq : Real.sqrt 277 ^ 2 = 277 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 277 := Real.sqrt_nonneg 277
  nlinarith

end UpperBoundK4

end Papers.arxiv_2410_08921
