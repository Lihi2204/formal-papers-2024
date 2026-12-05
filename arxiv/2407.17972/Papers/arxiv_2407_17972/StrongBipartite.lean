/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_17972.StrongProjectiveTorus

import Mathlib.Tactic.FinCases

/-!
# Strong $K_{2,m}$ Re-Embeddings and Torus Strongness Characterization

Formalizes Lemma `lemma:K2mstrong` ($H_{\mathcal{T}} \cong K_{2,m}$ for $m \ge 2$) and completes
the torus strongness characterization (Section 3.3) of Weiß–Niemeyer (`arXiv:2407.17972`) under
standard Lean axioms:

1. **Spherical $K_{2,m}$ geometry ($m \ge 2$)**: every spherical rotation map on
   `completeBipartiteGraph (Fin 2) (Fin m)` is a quadrangulation (`facePerm` has minimal period
   `4`), every facial walk of its all-twisted scheme is a simple 4-cycle, and when $m \ge 3$ any
   two opposite right-part corners along an all-twisted facial 4-cycle lie in distinct sector faces
   of the rotation map.
2. **Lemma `lemma:K2mstrong` (`isStrong_reembed_iff_isStrongK2m`)**: when
   `twistedSubgraph hM h3 T` is isomorphic to $K_{2,m}$ ($m \ge 2$), `EmbeddingScheme.reembed M T`
   is strong if and only if no two vertices in a size-2 partition class of $K_{2,m}$ are adjacent
   in `dualGraph M` (`Subgraph.IsStrongK2m`).
3. **Complete torus strongness characterization
   (`reembed_isOnTorus_and_isStrong_iff_isStrongTorus`)**: `EmbeddingScheme.reembed M T` is a
   strong embedding on the torus if and only if `twistedSubgraph hM h3 T` satisfies
   `Subgraph.IsStrongTorus`.

## Main declarations

* `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_completeBipartiteGraph_two`,
  `Papers.«arxiv-2407.17972».minimalPeriod_facePerm_completeBipartiteGraph_two`.
* `Papers.«arxiv-2407.17972».isStrong_reembed_iff_isStrongK2m`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_isStrongK2m`.
* `Papers.«arxiv-2407.17972».reembed_isOnTorus_and_isStrong_iff_isStrongTorus`.

## Source correspondence

* `Strong_Graph_Embeddings.tex`: Section 3.3
  (`\label{lemma:K2mstrong}`, lines 413–471).

## Formalization notes

* In Lemma `lemma:K2mstrong` (`m = 2`, $K_{2,2} \cong C_4$), *both* bipartition classes have size
  `2`, so both opposite vertex pairs must be non-adjacent in $G^\ast$ (as noted in the second
  sentence of Lemma `lemma:K2mstrong` and the plural phrasing in Theorem `theorem:main`(2)); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-- Local decidable adjacency instance on `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdjBip (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun _ _ ↦ by
  dsimp only [completeBipartiteGraph]; infer_instance

/-! ### 1. Combinatorics and Quadrangulations of $K_{2,m}$ ($m \ge 2$) -/

private def dartEquivK2m (m : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin m)).Dart ≃ (Fin 2 × Fin m) ⊕ (Fin m × Fin 2) where
  toFun d :=
    match hd1 : d.fst, hd2 : d.snd with
    | .inl i, .inr j => .inl (i, j)
    | .inr j, .inl i => .inr (j, i)
    | .inl i, .inl i' => False.elim (by have h := d.adj; rw [hd1, hd2] at h; simp at h)
    | .inr j, .inr j' => False.elim (by have h := d.adj; rw [hd1, hd2] at h; simp at h)
  invFun
    | .inl (i, j) => ⟨(.inl i, .inr j), by simp⟩
    | .inr (j, i) => ⟨(.inr j, .inl i), by simp⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, hadj⟩
    rcases u with i | j <;> rcases v with i' | j'
    · simp at hadj
    · rfl
    · rfl
    · simp at hadj
  right_inv x := by rcases x with ⟨i, j⟩ | ⟨j, i⟩ <;> rfl

private lemma card_dart_completeBipartiteGraph_two (m : ℕ) :
    Fintype.card (completeBipartiteGraph (Fin 2) (Fin m)).Dart = 4 * m := by
  rw [Fintype.card_congr (dartEquivK2m m), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma natCard_edgeSet_completeBipartiteGraph_two (m : ℕ) :
    Nat.card (completeBipartiteGraph (Fin 2) (Fin m)).edgeSet = 2 * m := by
  have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart
    (completeBipartiteGraph (Fin 2) (Fin m))
  rw [Nat.card_eq_fintype_card (α := (completeBipartiteGraph (Fin 2) (Fin m)).Dart),
    card_dart_completeBipartiteGraph_two] at h2
  omega

private lemma completeBipartiteGraph_two_twoConnected {m : ℕ} (hm : 2 ≤ m) :
    (completeBipartiteGraph (Fin 2) (Fin m)).IsVertexConnected 2 := by
  let K := completeBipartiteGraph (Fin 2) (Fin m)
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]; exact_mod_cast (by omega : 2 + 1 ≤ 2 + m), fun s hs ↦ ?_⟩
  have hexL : ∃ i₀ : Fin 2, Sum.inl i₀ ∉ s := by
    by_contra hall; push Not at hall
    have hsub : ({(Sum.inl 0 : Fin 2 ⊕ Fin m), Sum.inl 1} : Set _) ⊆ s := by
      rintro x (rfl | rfl) <;> exact hall _
    have hle := Set.encard_le_encard hsub
    rw [Set.encard_pair (fun h ↦ by cases h)] at hle
    exact not_le_of_gt hs hle
  have hexR : ∃ j₀ : Fin m, Sum.inr j₀ ∉ s := by
    by_contra hall; push Not at hall
    let b₀ : Fin m := ⟨0, by omega⟩
    let b₁ : Fin m := ⟨1, by omega⟩
    have hbne : (Sum.inr b₀ : Fin 2 ⊕ Fin m) ≠ Sum.inr b₁ := by
      intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [b₀, b₁] at hv; omega
    have hsub : ({(Sum.inr b₀ : Fin 2 ⊕ Fin m), Sum.inr b₁} : Set _) ⊆ s := by
      rintro x (rfl | rfl) <;> exact hall _
    have hle := Set.encard_le_encard hsub
    rw [Set.encard_pair hbne] at hle
    exact not_le_of_gt hs hle
  obtain ⟨i₀, hi₀⟩ := hexL
  obtain ⟨j₀, hj₀⟩ := hexR
  have hreach_base : ∀ u : ↥(sᶜ), (K.induce sᶜ).Reachable ⟨.inl i₀, hi₀⟩ u := fun ⟨u, hu⟩ ↦ by
    rcases u with i | j
    · have h1 : (K.induce sᶜ).Adj ⟨.inl i₀, hi₀⟩ ⟨.inr j₀, hj₀⟩ := by
        change K.Adj (.inl i₀) (.inr j₀); simp [K]
      have h2 : (K.induce sᶜ).Adj ⟨.inr j₀, hj₀⟩ ⟨.inl i, hu⟩ := by
        change K.Adj (.inr j₀) (.inl i); simp [K]
      exact h1.reachable.trans h2.reachable
    · exact Adj.reachable (show K.Adj (.inl i₀) (.inr j) by simp [K])
  exact fun u v ↦ (hreach_base u).symm.trans (hreach_base v)

/-- For every `m ≥ 1`, `completeBipartiteGraph (Fin 2) (Fin m)` has $\mathbb{F}_2$-Laplacian rank
`2`. -/
theorem finrank_range_laplacianZMod2_completeBipartiteGraph_two {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank (ZMod 2)
      (LinearMap.range (laplacianZMod2 (completeBipartiteGraph (Fin 2) (Fin m)))) = 2 := by
  rcases Nat.even_or_odd m with ⟨k, heq⟩ | ⟨k, heq⟩
  · have hk : 1 ≤ k := by omega
    have hm_eq : m = 2 * k := by omega
    subst hm_eq
    exact finrank_range_laplacianZMod2_completeBipartiteGraph_two_even hk
  · let k' := k + 1
    have hk' : 1 ≤ k' := by omega
    have hm_eq : m = 2 * k' - 1 := by omega
    subst hm_eq
    exact finrank_range_laplacianZMod2_completeBipartiteGraph_two_odd hk'

private lemma k2m_dart_snd_of_fst_inl {m : ℕ} (d : (completeBipartiteGraph (Fin 2) (Fin m)).Dart)
    {i : Fin 2} (hf : d.fst = .inl i) : ∃ b : Fin m, d.snd = .inr b := by
  rcases hs : d.snd with i' | b
  · exfalso; have hadj := d.adj; rw [hf, hs] at hadj; simp at hadj
  · exact ⟨b, rfl⟩

private lemma k2m_dart_snd_of_fst_inr {m : ℕ} (d : (completeBipartiteGraph (Fin 2) (Fin m)).Dart)
    {b : Fin m} (hf : d.fst = .inr b) : ∃ i : Fin 2, d.snd = .inl i := by
  rcases hs : d.snd with i | b'
  · exact ⟨i, rfl⟩
  · exfalso; have hadj := d.adj; rw [hf, hs] at hadj; simp at hadj

private lemma k2m_dart_fst_of_snd_inr {m : ℕ} (d : (completeBipartiteGraph (Fin 2) (Fin m)).Dart)
    {b : Fin m} (hs : d.snd = .inr b) : ∃ i : Fin 2, d.fst = .inl i :=
  k2m_dart_snd_of_fst_inr d.symm hs

private lemma rot_sq_at_inr {m : ℕ}
    (ρ : RotationMap (completeBipartiteGraph (Fin 2) (Fin m)))
    {d : (completeBipartiteGraph (Fin 2) (Fin m)).Dart} {b : Fin m} (hd : d.fst = .inr b) :
    ρ.rot d ≠ d ∧ ρ.rot (ρ.rot d) = d := by
  have hdeg : (completeBipartiteGraph (Fin 2) (Fin m)).degree d.fst = 2 := by
    rw [hd, completeBipartiteGraph_degree_inr]
  have hne : ρ.rot d ≠ d := rot_ne_self_of_deg_ge_two ρ (by omega)
  refine ⟨hne, ?_⟩
  have hf1 : (ρ.rot d).fst = .inr b := (ρ.fst_rot d).trans hd
  have hf2 : (ρ.rot (ρ.rot d)).fst = .inr b := (ρ.fst_rot _).trans hf1
  obtain ⟨i₀, hs0⟩ := k2m_dart_snd_of_fst_inr d hd
  obtain ⟨i₁, hs1⟩ := k2m_dart_snd_of_fst_inr (ρ.rot d) hf1
  obtain ⟨i₂, hs2⟩ := k2m_dart_snd_of_fst_inr (ρ.rot (ρ.rot d)) hf2
  have hi10 : i₁ ≠ i₀ := fun h ↦ hne (Dart.ext _ _ (Prod.ext (hf1.trans hd.symm)
    (hs1.trans (h ▸ hs0.symm))))
  have hi21 : i₂ ≠ i₁ := fun h ↦ (ρ.rot.injective.ne hne)
    (Dart.ext _ _ (Prod.ext (hf2.trans hf1.symm) (hs2.trans (h ▸ hs1.symm))))
  have hfin2 : ∀ a b c : Fin 2, b ≠ a → c ≠ b → c = a := by decide
  have hi20 : i₂ = i₀ := hfin2 i₀ i₁ i₂ hi10 hi21
  exact Dart.ext _ _ (Prod.ext (hf2.trans hd.symm) (hs2.trans (hi20 ▸ hs0.symm)))

private lemma facePerm_iterate_isLeft {m : ℕ}
    (ρ : RotationMap (completeBipartiteGraph (Fin 2) (Fin m))) :
    ∀ (k : ℕ) (d : (completeBipartiteGraph (Fin 2) (Fin m)).Dart),
      (((ρ.facePerm^[k]) d).fst).isLeft = if Even k then d.fst.isLeft else !d.fst.isLeft
  | 0, d => by simp
  | k + 1, d => by
    have hstep : ∀ x : (completeBipartiteGraph (Fin 2) (Fin m)).Dart,
        (ρ.facePerm x).fst.isLeft = !x.fst.isLeft := fun x ↦ by
      rw [ρ.fst_facePerm]
      have hadj := x.adj
      rcases hx1 : x.fst with i | b <;> rcases hx2 : x.snd with i' | b'
      · rw [hx1, hx2] at hadj; simp at hadj
      · rfl
      · rfl
      · rw [hx1, hx2] at hadj; simp at hadj
    rw [Function.iterate_succ_apply', hstep, facePerm_iterate_isLeft ρ k d]
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : Even (t + t) := ⟨t, rfl⟩
      have h2 : ¬ Even (t + t + 1) := by rintro ⟨u, hu⟩; omega
      simp [h1, h2]
    · have h1 : ¬ Even (2 * t + 1) := by rintro ⟨u, hu⟩; omega
      have h2 : Even (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
      simp [h1, h2]

/-- Every face of any spherical rotation map on `completeBipartiteGraph (Fin 2) (Fin m)` (`m ≥ 2`)
has length `4`. -/
theorem minimalPeriod_facePerm_completeBipartiteGraph_two {m : ℕ} (hm : 2 ≤ m)
    (ρ : RotationMap (completeBipartiteGraph (Fin 2) (Fin m))) (hρ : ρ.IsSpherical)
    (d : (completeBipartiteGraph (Fin 2) (Fin m)).Dart) :
    Function.minimalPeriod ρ.facePerm d = 4 := by
  classical
  let K := completeBipartiteGraph (Fin 2) (Fin m)
  have h2conn := completeBipartiteGraph_two_twoConnected hm
  have hconn : K.Connected := h2conn.connected (by decide)
  have hni : ∀ v : Fin 2 ⊕ Fin m, ∃ w, K.Adj v w :=
    completeBipartiteGraph_fin_no_isolated (by decide) (by omega)
  have _ : Finite ρ.Face := Quotient.finite _
  have _ : Fintype ρ.Face := Fintype.ofFinite _
  have _ : Nonempty K.Dart := ⟨⟨(.inl 0, .inr ⟨0, by omega⟩), by simp [K]⟩⟩
  have hcardV : Fintype.card (Fin 2 ⊕ Fin m) = 2 + m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcardF : Fintype.card ρ.Face = m := by
    have hs := (ρ.isSpherical_iff_of_connected hconn).mp hρ
    rw [ρ.orbitCount_rot_eq_card hni, RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet,
      TauCeti.orbitCount_def] at hs
    change Nat.card (Fin 2 ⊕ Fin m) + Nat.card K.edgeSet + Nat.card ρ.Face =
      Nat.card K.Dart + 2 at hs
    rw [Nat.card_eq_fintype_card (α := Fin 2 ⊕ Fin m), hcardV,
      natCard_edgeSet_completeBipartiteGraph_two,
      Nat.card_eq_fintype_card (α := K.Dart), card_dart_completeBipartiteGraph_two,
      Nat.card_eq_fintype_card (α := ρ.Face)] at hs
    omega
  let flen (f : ρ.Face) : ℕ := (Finset.univ.filter fun x : K.Dart ↦ ρ.faceOf x = f).card
  have hflen_eq : ∀ x : K.Dart,
      flen (ρ.faceOf x) = Function.minimalPeriod ρ.facePerm x := fun x ↦ by
    dsimp only [flen]
    rw [← Fintype.card_subtype, ← Fintype.card_fin (Function.minimalPeriod ρ.facePerm x)]
    refine Fintype.card_congr (Equiv.ofBijective
      (fun i : Fin (Function.minimalPeriod ρ.facePerm x) ↦
        (⟨(ρ.facePerm^[i.1]) x, ρ.faceOf_facePerm_iterate i.1 x⟩ :
          {y : K.Dart // ρ.faceOf y = ρ.faceOf x}))
      ⟨fun i j h ↦ Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
          (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq (ρ.faceOf_eq_iff.mp hy.symm)
         have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
           (ρ.facePerm.injective.mem_periodicPts x)
         refine ⟨⟨k % Function.minimalPeriod ρ.facePerm x, Nat.mod_lt k hpos⟩, Subtype.ext ?_⟩
         change (ρ.facePerm^[k % Function.minimalPeriod ρ.facePerm x]) x = y
         rw [Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hk]⟩).symm
  have hV3 : 3 ≤ Nat.card (Fin 2 ⊕ Fin m) := by
    rw [Nat.card_eq_fintype_card, hcardV]; omega
  have hflen_ge4 : ∀ f : ρ.Face, 4 ≤ flen f := fun f ↦ by
    obtain ⟨x, rfl⟩ : ∃ x, ρ.faceOf x = f := ⟨Quotient.out f, Quotient.out_eq f⟩
    rw [hflen_eq x]
    have hge3 : 3 ≤ Function.minimalPeriod ρ.facePerm x := by
      have h := (hρ.isCycle_faceCycle h2conn hV3 x).three_le_length
      rwa [ρ.faceCycle_length x] at h
    have hev : Even (Function.minimalPeriod ρ.facePerm x) := by
      have hper : (ρ.facePerm^[Function.minimalPeriod ρ.facePerm x]) x = x :=
        Function.iterate_minimalPeriod
      have hl := congrArg (fun z : K.Dart ↦ z.fst.isLeft) hper
      rw [facePerm_iterate_isLeft ρ] at hl
      by_contra hodd
      rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim] at hl
      exact Bool.not_ne_self x.fst.isLeft hl
    obtain ⟨t, ht⟩ := hev; omega
  have hsum_fl : ∑ f : ρ.Face, flen f = 4 * m := by
    have hp := (Finset.card_eq_sum_card_fiberwise
      (f := ρ.faceOf) (s := (Finset.univ : Finset K.Dart))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [Finset.card_univ, card_dart_completeBipartiteGraph_two] at hp; exact hp
  rw [← hflen_eq d]
  by_contra hne
  have hgt : 4 < flen (ρ.faceOf d) := lt_of_le_of_ne (hflen_ge4 _) (Ne.symm hne)
  have hlt : ∑ _f : ρ.Face, 4 < ∑ f : ρ.Face, flen f :=
    Finset.sum_lt_sum (fun f _ ↦ hflen_ge4 f) ⟨ρ.faceOf d, Finset.mem_univ _, hgt⟩
  rw [Finset.sum_const, Finset.card_univ, hcardF, smul_eq_mul] at hlt
  omega

private lemma unique_inl_in_fourCycle {m : ℕ} (hm : 2 ≤ m)
    (ρ : RotationMap (completeBipartiteGraph (Fin 2) (Fin m))) (hρ : ρ.IsSpherical)
    {g x : (completeBipartiteGraph (Fin 2) (Fin m)).Dart} {i₀ i₁ : Fin 2}
    (hg0 : g.fst = .inl i₀) (hg1 : (ρ.facePerm g).snd = .inl i₁) (hne : i₁ ≠ i₀)
    (hface : ρ.faceOf g = ρ.faceOf x) :
    (x.fst = .inl i₀ → x = g) ∧ (x.fst = .inl i₁ → x = (ρ.facePerm^[2]) g) := by
  have hper4 := minimalPeriod_facePerm_completeBipartiteGraph_two hm ρ hρ g
  obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq (ρ.faceOf_eq_iff.mp hface)
  have hmod : (ρ.facePerm^[k % 4]) g = x := by
    rw [← hper4, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hk]
  obtain ⟨b₀, hgs⟩ := k2m_dart_snd_of_fst_inl g hg0
  have hf1 : (ρ.facePerm g).fst = .inr b₀ := (ρ.fst_facePerm g).trans hgs
  have hf2 : ((ρ.facePerm^[2]) g).fst = .inl i₁ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, ρ.fst_facePerm]; exact hg1
  obtain ⟨b₁, hs2⟩ := k2m_dart_snd_of_fst_inl ((ρ.facePerm^[2]) g) hf2
  have hf3 : ((ρ.facePerm^[3]) g).fst = .inr b₁ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', ρ.fst_facePerm]; exact hs2
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hm0 | hm1 | hm2 | hm3
  · rw [hm0, Function.iterate_zero_apply] at hmod
    subst hmod
    exact ⟨fun _ ↦ rfl, fun h ↦ absurd (Sum.inl.inj (h.symm.trans hg0)) hne⟩
  · rw [hm1, Function.iterate_one] at hmod
    subst hmod
    exact ⟨fun h ↦ (Bool.false_ne_true (congrArg Sum.isLeft (hf1.symm.trans h))).elim,
      fun h ↦ (Bool.false_ne_true (congrArg Sum.isLeft (hf1.symm.trans h))).elim⟩
  · rw [hm2] at hmod
    subst hmod
    exact ⟨fun h ↦ absurd (Sum.inl.inj (hf2.symm.trans h)) hne, fun _ ↦ rfl⟩
  · rw [hm3] at hmod
    subst hmod
    exact ⟨fun h ↦ (Bool.false_ne_true (congrArg Sum.isLeft (hf3.symm.trans h))).elim,
      fun h ↦ (Bool.false_ne_true (congrArg Sum.isLeft (hf3.symm.trans h))).elim⟩

private lemma modelCornerFace_ne_two_step_inr {m : ℕ} (hm : 3 ≤ m)
    (ρ : RotationMap (completeBipartiteGraph (Fin 2) (Fin m))) (hρ : ρ.IsSpherical)
    (q : (completeBipartiteGraph (Fin 2) (Fin m)).Dart × Bool) {b : Fin m}
    (hq : q.1.snd = .inr b) :
    modelCornerFace ρ q ≠
      modelCornerFace ρ (((EmbeddingScheme.reembed ρ Set.univ).faceStep^[2]) q) := by
  let E_K := EmbeddingScheme.reembed ρ Set.univ
  rcases q with ⟨d, _ | _⟩
  · obtain ⟨i, hdi⟩ := k2m_dart_fst_of_snd_inr d hq
    set h₁ := ρ.rot⁻¹ d.symm
    have hh₁_fst : h₁.fst = .inr b := (ρ.fst_rot_inv d.symm).trans hq
    obtain ⟨i', hh₁_snd⟩ := k2m_dart_snd_of_fst_inr h₁ hh₁_fst
    have hi_ne : i ≠ i' := fun heq ↦ by
      have hd_eq : h₁ = d.symm := Dart.ext _ _ (Prod.ext (hh₁_fst.trans hq.symm)
        (hh₁_snd.trans (heq ▸ hdi.symm)))
      exact (rot_sq_at_inr ρ hq).1 ((ρ.rot.right_inv d.symm).symm.trans (congrArg ρ.rot hd_eq)).symm
    set g₀ := h₁.symm
    have hg₀_fst : g₀.fst = .inl i' := hh₁_snd
    have hfp_g₀ : ρ.facePerm g₀ = d.symm := by
      rw [RotationMap.facePerm_apply]; exact ρ.rot.right_inv d.symm
    have hg₀_fp_snd : (ρ.facePerm g₀).snd = .inl i := by rw [hfp_g₀]; exact hdi
    have hstep2 : (E_K.faceStep^[2]) (d, false) = (ρ.rot g₀, false) := by
      have hs1 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ h₁).mpr (Set.mem_univ _)
      have hs2 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ (ρ.rot g₀)).mpr
        (Set.mem_univ _)
      rw [Function.iterate_succ_apply', Function.iterate_one,
        E_K.faceStep_apply d false, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_false, show ρ.rot⁻¹ d.symm = h₁ from rfl, hs1,
        show (false == false) = true from rfl,
        EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_true, hs2]
      rfl
    rw [hstep2]
    intro hcf
    change ρ.faceOf d.symm = ρ.faceOf (ρ.rot g₀).symm at hcf
    set z := ρ.facePerm (ρ.rot g₀).symm
    have hz_fst : z.fst = .inl i' := by
      rw [ρ.fst_facePerm]; exact (ρ.fst_rot g₀).trans hg₀_fst
    have hface_gz : ρ.faceOf g₀ = ρ.faceOf z := by
      calc ρ.faceOf g₀ = ρ.faceOf (ρ.facePerm g₀) := (ρ.faceOf_facePerm g₀).symm
        _ = ρ.faceOf d.symm := by rw [hfp_g₀]
        _ = ρ.faceOf (ρ.rot g₀).symm := hcf
        _ = ρ.faceOf z := (ρ.faceOf_facePerm _).symm
    have hz_eq : z = g₀ :=
      (unique_inl_in_fourCycle (by omega) ρ hρ hg₀_fst hg₀_fp_snd hi_ne hface_gz).1 hz_fst
    have hsq : ρ.rot (ρ.rot g₀) = g₀ := by simpa [z, RotationMap.facePerm_apply] using hz_eq
    have hinv_eq : ρ.rot g₀ = ρ.rot⁻¹ g₀ :=
      ρ.rot.injective (hsq.trans (ρ.rot.right_inv g₀).symm)
    exact rot_ne_rot_inv_of_deg_ge_three ρ
      (by rw [hg₀_fst, completeBipartiteGraph_degree_inl]; exact hm) hinv_eq
  · obtain ⟨i, hdi⟩ := k2m_dart_fst_of_snd_inr d hq
    set g₁ := ρ.facePerm d
    have hg₁_fst : g₁.fst = .inr b := (ρ.fst_facePerm d).trans hq
    obtain ⟨i', hg₁_snd⟩ := k2m_dart_snd_of_fst_inr g₁ hg₁_fst
    have hi'_ne : i' ≠ i := fun heq ↦ by
      have hg₁_eq : g₁ = d.symm := Dart.ext _ _ (Prod.ext (hg₁_fst.trans hq.symm)
        (hg₁_snd.trans (heq ▸ hdi.symm)))
      exact (rot_sq_at_inr ρ hq).1 hg₁_eq
    set x := ρ.rot⁻¹ g₁.symm
    have hx_fst : x.fst = .inl i' := (ρ.fst_rot_inv g₁.symm).trans hg₁_snd
    have hstep2 : (E_K.faceStep^[2]) (d, true) = (x, true) := by
      have hs1 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ g₁).mpr (Set.mem_univ _)
      have hs2 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ x).mpr (Set.mem_univ _)
      rw [Function.iterate_succ_apply', Function.iterate_one,
        E_K.faceStep_apply d true, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_true, show ρ.rot d.symm = g₁ from rfl, hs1,
        show (true == false) = false from rfl,
        EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_false, show ρ.rot⁻¹ g₁.symm = x from rfl, hs2]
      rfl
    rw [hstep2]
    intro hcf
    change ρ.faceOf d = ρ.faceOf x at hcf
    have hx_eq : x = (ρ.facePerm^[2]) d :=
      (unique_inl_in_fourCycle (by omega) ρ hρ hdi hg₁_snd hi'_ne hcf).2 hx_fst
    have hx_rot : x = ρ.rot g₁.symm := by
      rw [hx_eq, Function.iterate_succ_apply', Function.iterate_one]
      rfl
    have hinv_eq : ρ.rot g₁.symm = ρ.rot⁻¹ g₁.symm := hx_rot.symm
    exact rot_ne_rot_inv_of_deg_ge_three ρ
      (by change 3 ≤ (completeBipartiteGraph (Fin 2) (Fin m)).degree g₁.snd
          rw [hg₁_snd, completeBipartiteGraph_degree_inl]; exact hm) hinv_eq

/-! ### 2. Visited-Edge Chord Helpers and Lemma `lemma:K2mstrong` -/

private lemma perm_inv_iterate_sub_bip {α : Type*} (σ : Perm α) (x : α) :
    ∀ k j : ℕ, j ≤ k → ((σ⁻¹ : Perm α)^[j]) ((σ^[k]) x) = (σ^[k - j]) x
  | _, 0, _ => by simp
  | k, j + 1, hjk => by
    rw [Function.iterate_succ_apply', perm_inv_iterate_sub_bip σ x k j (by omega),
      show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    exact σ.left_inv _

private lemma adj_dualGraph_of_mem_visitedEdges_both {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    (hne : r₁.1.snd.1 ≠ r₂.1.snd.1) {x : Sym2 M.Face}
    (hx₁ : x ∈ visitedEdges hM h3 T r₁) (hx₂ : x ∈ visitedEdges hM h3 T r₂) :
    (dualGraph M).Adj r₁.1.snd.1 r₂.1.snd.1 := by
  obtain ⟨d₁, hd₁, he₁⟩ := (mem_visitedEdges_iff hM h3 T r₁ x).mp hx₁
  obtain ⟨d₂, hd₂, he₂⟩ := (mem_visitedEdges_iff hM h3 T r₂ x).mp hx₂
  have hf1 := visitedDualDarts_fst hM h3 T r₁ hd₁
  have hf2 := visitedDualDarts_fst hM h3 T r₂ hd₂
  rcases dart_eq_or_eq_symm_of_edge_eq (he₁.trans he₂.symm) with hdeq | hsym
  · exact absurd
      (hf1.symm.trans ((congrArg (fun z : (dualGraph M).Dart ↦ z.fst) hdeq).trans hf2)) hne
  · have hsnd : d₁.snd = r₂.1.snd.1 := by rw [← d₁.fst_symm, hsym]; exact hf2
    rw [← hf1, ← hsnd]; exact d₁.adj

private lemma mem_visitedEdges_nextSubDart_of_chord {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    [Finite M.Face] (d : (dualGraph M).Dart)
    (hd : ¬ (twistedSubgraph hM h3 T).Adj d.fst d.snd)
    (hv₁ : d.fst ∈ (twistedSubgraph hM h3 T).verts) :
    d.edge ∈ visitedEdges hM h3 T
      ((nextSubDart (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T)
        (dualRotMap hM h3) d hv₁).symm, false) := by
  let H := twistedSubgraph hM h3 T
  let hni := twistedSubgraph_no_isolated hM h3 T
  let N := dualRotMap hM h3
  set e₁ := nextSubDart H hni N d hv₁
  obtain ⟨k, hk0, hkeq, hkmin⟩ := nextSubDart_spec H hni N d hv₁
  have hinv_iter : ∀ j : ℕ, j ≤ k →
      (((EmbeddingScheme.signedRot N false)^[j]) (subDartIncl e₁.symm.symm)) =
        (N.rot^[k - j]) d := fun j hjk ↦ by
    rw [Dart.symm_symm, signedRot_false_eq, hkeq]
    exact perm_inv_iterate_sub_bip N.rot d k j hjk
  have hk_lt : k < dualReturnSteps hM h3 T (e₁.symm, false) := by
    by_contra hle
    have hle' : dualReturnSteps hM h3 T (e₁.symm, false) ≤ k := Nat.le_of_not_gt hle
    have hpos := dualReturnSteps_pos hM h3 T (e₁.symm, false)
    have hadj := dualReturnSteps_adj hM h3 T (e₁.symm, false)
    dsimp only at hadj
    rw [hinv_iter _ hle'] at hadj
    rcases eq_or_lt_of_le hle' with hEq | hlt
    · rw [hEq, Nat.sub_self, Function.iterate_zero_apply] at hadj
      exact hd hadj
    · exact hkmin (k - dualReturnSteps hM h3 T (e₁.symm, false)) (by omega) (by omega) hadj
  refine (mem_visitedEdges_iff hM h3 T (e₁.symm, false) d.edge).mpr ⟨d, ?_, rfl⟩
  rw [mem_visitedDualDarts_iff]
  exact ⟨k, hk0, hk_lt, by simpa using hinv_iter k le_rfl⟩

private def swapBipartite22 :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv := Equiv.sumComm (Fin 2) (Fin 2)
  map_rel_iff' {x y} := by rcases x with _ | _ <;> rcases y with _ | _ <;> simp

private lemma not_adj_dualGraph_inl_of_isStrong {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V)) {m : ℕ} (hm : 2 ≤ m)
    (e : (twistedSubgraph hM h3 T).coe ≃g completeBipartiteGraph (Fin 2) (Fin m))
    (hStrong : (EmbeddingScheme.reembed M T).IsStrong) :
    ¬ (dualGraph M).Adj (e.symm (.inl 0)).1 (e.symm (.inl 1)).1 := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  let H := twistedSubgraph hM h3 T
  let K := completeBipartiteGraph (Fin 2) (Fin m)
  let hni := twistedSubgraph_no_isolated hM h3 T
  let N := dualRotMap hM h3
  let ρ₀ := twistedSubgraphRotMap hM h3 T
  let E₀ := dualSubgraphReembed hM h3 T
  let ρ := ρ₀.mapIso e
  let E_K := EmbeddingScheme.reembed ρ Set.univ
  have hρ : ρ.IsSpherical := (twistedSubgraphRotMap_isSpherical hM h3 T).mapIso e
  let ed := RotationMap.isoDartEquiv e
  let es : H.coe.Dart × Bool ≃ K.Dart × Bool :=
    { toFun := fun q ↦ (ed q.1, q.2)
      invFun := fun q ↦ (ed.symm q.1, q.2)
      left_inv := fun ⟨x, b⟩ ↦ Prod.ext (ed.symm_apply_apply x) rfl
      right_inv := fun ⟨x, b⟩ ↦ Prod.ext (ed.apply_symm_apply x) rfl }
  have hed_symm : ∀ x, ed x.symm = (ed x).symm := fun _ ↦ Dart.ext _ _ rfl
  have hstep : ∀ q, es (E₀.faceStep q) = E_K.faceStep (es q) := by
    rintro ⟨x, _ | _⟩
    · change (ed ((E₀.faceStep (x, false)).1), (E₀.faceStep (x, false)).2) =
        E_K.faceStep (ed x, false)
      rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.faceStep_apply,
        dualSubgraphReembed_rotMap, dualSubgraphReembed_sig,
        EmbeddingScheme.reembed_rotMap, EmbeddingScheme.signedRot_false,
        EmbeddingScheme.signedRot_false, ← hed_symm x,
        (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _)]
      exact Prod.ext (mapIso_rot_inv_apply e ρ₀ x.symm).symm rfl
    · change (ed ((E₀.faceStep (x, true)).1), (E₀.faceStep (x, true)).2) =
        E_K.faceStep (ed x, true)
      have hrot : ρ.rot (ed x).symm = ed (ρ₀.rot x.symm) := by
        rw [← hed_symm x]
        change ed (ρ₀.rot (ed.symm (ed x.symm))) = _
        rw [ed.symm_apply_apply]
      rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.faceStep_apply,
        dualSubgraphReembed_rotMap, dualSubgraphReembed_sig,
        EmbeddingScheme.reembed_rotMap, EmbeddingScheme.signedRot_true,
        EmbeddingScheme.signedRot_true, hrot,
        (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _)]
  have hiter : ∀ (k : ℕ) (q), es ((E₀.faceStep^[k]) q) = (E_K.faceStep^[k]) (es q) := fun k q ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  have hstate : ∀ (q) (k : ℕ), es (E₀.faceWalkState q k) = E_K.faceWalkState (es q) k :=
    fun q k ↦ by
      change es ((E₀.faceStep ^ k) q) = (E_K.faceStep ^ k) (es q)
      rw [Perm.coe_pow, Perm.coe_pow, hiter]
  have hlen : ∀ q, E₀.faceWalkLen q = E_K.faceWalkLen (es q) := fun q ↦ by
    change Function.minimalPeriod E₀.faceStep q = Function.minimalPeriod E_K.faceStep (es q)
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter n q, es.injective.eq_iff]
  have hdegK : ∀ w : Fin 2 ⊕ Fin m, 2 ≤ K.degree w := fun w ↦ by
    rcases w with _ | _
    · simp [K]; omega
    · simp [K]
  have hdartK : Fintype.card K.Dart =
      4 * (Fintype.card (Fin 2 ⊕ Fin m) -
        Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 K))) := by
    rw [card_dart_completeBipartiteGraph_two, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, finrank_range_laplacianZMod2_completeBipartiteGraph_two (by omega)]
    omega
  have hsimple : ∀ r, E₀.IsEdgeSimpleFace r := by
    intro r
    rw [EmbeddingScheme.isEdgeSimpleFace_def]
    intro i₁ i₂ hed
    dsimp only at hed
    have hspec := (allTwisted_faceWalkLen_four_and_isFacialCycle hdegK hdartK ρ hρ
      (es r)).2.isEdgeSimpleFace
    rw [EmbeddingScheme.isEdgeSimpleFace_def] at hspec
    have hedge_K : E_K.faceWalkEdge (es r) i₁.1 = E_K.faceWalkEdge (es r) i₂.1 := by
      have hs1 : (E_K.faceWalkState (es r) i₁.1).1 = ed (E₀.faceWalkState r i₁.1).1 :=
        (congrArg Prod.fst (hstate r i₁.1)).symm
      have hs2 : (E_K.faceWalkState (es r) i₂.1).1 = ed (E₀.faceWalkState r i₂.1).1 :=
        (congrArg Prod.fst (hstate r i₂.1)).symm
      change ((E_K.faceWalkState (es r) i₁.1).1).edge = ((E_K.faceWalkState (es r) i₂.1).1).edge
      rw [hs1, hs2]
      change Sym2.map e (E₀.faceWalkEdge r i₁.1) = Sym2.map e (E₀.faceWalkEdge r i₂.1)
      rw [hed]
    exact Fin.cast_injective (hlen r) (hspec hedge_K)
  have hdisj := (isStrong_reembed_iff_visitedEdges_pairwiseDisjoint hM h3 T hcubic hsimple).mp
    hStrong
  set w₀ := e.symm (.inl 0)
  set w₁ := e.symm (.inl 1)
  intro hadj
  have hnotH : ¬ H.Adj w₀.1 w₁.1 := fun hH ↦ by
    have hK : K.Adj (e w₀) (e w₁) := e.map_rel_iff.mpr hH
    simp [w₀, w₁, K] at hK
  let d : (dualGraph M).Dart := ⟨(w₀.1, w₁.1), hadj⟩
  let e₁ := nextSubDart H hni N d w₀.2
  let e₂ := nextSubDart H hni N d.symm w₁.2
  have he₁_fst : e₁.fst = w₀ := by
    obtain ⟨k₁, _, hk₁eq, _⟩ := nextSubDart_spec H hni N d w₀.2
    have hfst_iter : ∀ n : ℕ, ((N.rot^[n]) d).fst = d.fst := fun n ↦ by
      induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', N.fst_rot, ih]
    exact Subtype.ext ((congrArg (fun z : (dualGraph M).Dart ↦ z.fst) hk₁eq).trans (hfst_iter k₁))
  have he₂_fst : e₂.fst = w₁ := by
    obtain ⟨k₂, _, hk₂eq, _⟩ := nextSubDart_spec H hni N d.symm w₁.2
    have hfst_iter : ∀ n : ℕ, ((N.rot^[n]) d.symm).fst = d.symm.fst := fun n ↦ by
      induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', N.fst_rot, ih]
    exact Subtype.ext ((congrArg (fun z : (dualGraph M).Dart ↦ z.fst) hk₂eq).trans (hfst_iter k₂))
  have h2connG : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have hconnG : G.Connected := h2connG.connected (by decide)
  have _ : Nonempty G.Dart := by
    have hcard : 3 ≤ Nat.card V := h2connG.add_one_le_natCard (n := 2)
    obtain ⟨v₀⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V)).1
    obtain ⟨u₀, _, _, hadj₀, _⟩ := RotationMap.exists_two_neighbors_of_twoConnected h2connG hcard v₀
    exact ⟨⟨(v₀, u₀), hadj₀⟩⟩
  have hconnH : H.coe.Connected :=
    (e.isVertexConnected_iff.mp (completeBipartiteGraph_two_twoConnected hm)).connected (by decide)
  have hsec0 : (N.restrictSubgraph H hni).faceOf e₁ = (N.restrictSubgraph H hni).faceOf e₂ :=
    restrictSubgraph_sectorFace_eq (dualGraph_connected M hconnG) (dualRotMap_isSpherical hM h3)
      H hni hconnH d hnotH w₀.2 w₁.2
  have hface_ρ₀ : ρ₀.faceOf e₁ = ρ₀.faceOf e₂ := by
    have heq_fin : hfin =
        (let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
         Quotient.finite _) := Subsingleton.elim _ _
    subst heq_fin
    exact hsec0
  have hface_ρ : ρ.faceOf (ed e₁) = ρ.faceOf (ed e₂) :=
    (mapIso_faceOf_eq_iff e ρ₀ e₁ e₂).mpr hface_ρ₀
  set g₀ := ed e₁
  have hg₀_fst : g₀.fst = .inl 0 := by
    change e e₁.fst = .inl 0; rw [he₁_fst]; exact e.apply_symm_apply (.inl 0)
  have hed₂_fst : (ed e₂).fst = .inl 1 := by
    change e e₂.fst = .inl 1; rw [he₂_fst]; exact e.apply_symm_apply (.inl 1)
  obtain ⟨b₁, hg₀_snd⟩ := k2m_dart_snd_of_fst_inl g₀ hg₀_fst
  set g₁ := ρ.facePerm g₀
  have hg₁_fst : g₁.fst = .inr b₁ := (ρ.fst_facePerm g₀).trans hg₀_snd
  obtain ⟨i', hg₁_snd⟩ := k2m_dart_snd_of_fst_inr g₁ hg₁_fst
  have hi'_ne : i' ≠ 0 := fun h0 ↦ by
    have hgs : g₁ = g₀.symm := Dart.ext _ _ (Prod.ext (hg₁_fst.trans hg₀_snd.symm)
      (hg₁_snd.trans (h0 ▸ hg₀_fst.symm)))
    exact (rot_sq_at_inr ρ (show g₀.symm.fst = .inr b₁ from hg₀_snd)).1 hgs
  have hi'_eq : i' = 1 := by fin_cases i' <;> [exact absurd rfl hi'_ne; rfl]
  rw [hi'_eq] at hg₁_snd
  have hed₂_eq : ed e₂ = (ρ.facePerm^[2]) g₀ :=
    (unique_inl_in_fourCycle hm ρ hρ hg₀_fst hg₁_snd (by decide) hface_ρ).2 hed₂_fst
  set g₂ := (ρ.facePerm^[2]) g₀
  set g₃ := ρ.facePerm g₂
  have hfp4 : ρ.facePerm g₃ = g₀ := by
    change (ρ.facePerm^[4]) g₀ = g₀
    rw [← minimalPeriod_facePerm_completeBipartiteGraph_two hm ρ hρ g₀]
    exact Function.iterate_minimalPeriod
  have hrot_inv_g₀ : ρ.rot⁻¹ g₀ = g₃.symm :=
    ρ.rot.injective ((ρ.rot.right_inv g₀).trans hfp4.symm)
  have hg₂_fst : g₂.fst = .inl 1 := hed₂_eq ▸ hed₂_fst
  obtain ⟨b₂, hg₂_snd⟩ := k2m_dart_snd_of_fst_inl g₂ hg₂_fst
  have hrot_g₃ : ρ.rot g₃ = g₂.symm :=
    (rot_sq_at_inr ρ (show g₂.symm.fst = .inr b₂ from hg₂_snd)).2
  have hstep2_K : (E_K.faceStep^[2]) (g₀.symm, false) = ((ed e₂).symm, false) := by
    have hs1 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ g₃.symm).mpr (Set.mem_univ _)
    have hs2 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ g₂.symm).mpr (Set.mem_univ _)
    rw [Function.iterate_succ_apply', Function.iterate_one,
      E_K.faceStep_apply g₀.symm false, EmbeddingScheme.reembed_rotMap,
      EmbeddingScheme.signedRot_false, Dart.symm_symm, hrot_inv_g₀, hs1,
      show (false == false) = true from rfl,
      EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
      EmbeddingScheme.signedRot_true, Dart.symm_symm, hrot_g₃, hs2, hed₂_eq]
    rfl
  have hstate2 : E₀.faceWalkState (e₁.symm, false) 2 = (e₂.symm, false) := by
    apply es.injective
    rw [hstate (e₁.symm, false) 2]
    change (E_K.faceStep ^ 2) (ed e₁.symm, false) = (ed e₂.symm, false)
    rw [Perm.coe_pow, hed_symm e₁, hed_symm e₂]
    exact hstep2_K
  have hlen4_r : E₀.faceWalkLen (e₁.symm, false) = 4 :=
    (hlen (e₁.symm, false)).trans
      (allTwisted_faceWalkLen_four_and_isFacialCycle hdegK hdartK ρ hρ _).1
  have hm1 : d.edge ∈ visitedEdges hM h3 T (e₁.symm, false) :=
    mem_visitedEdges_nextSubDart_of_chord hM h3 T d hnotH w₀.2
  have hm2 : d.edge ∈ visitedEdges hM h3 T (e₂.symm, false) := by
    have hm2' := mem_visitedEdges_nextSubDart_of_chord hM h3 T d.symm (fun h ↦ hnotH h.symm) w₁.2
    rwa [Dart.edge_symm] at hm2'
  let idx0 : Fin (E₀.faceWalkLen (e₁.symm, false)) := ⟨0, by omega⟩
  let idx2 : Fin (E₀.faceWalkLen (e₁.symm, false)) := ⟨2, by omega⟩
  have hi02_ne : idx0 ≠ idx2 :=
    fun h ↦ by have hv : (0 : ℕ) = 2 := congrArg Fin.val h; omega
  have hpair := hdisj (e₁.symm, false)
  have hd_pair := @hpair idx0 idx2 hi02_ne
  dsimp only [idx0, idx2] at hd_pair
  rw [EmbeddingScheme.faceWalkState_zero, hstate2] at hd_pair
  exact hd_pair hm1 hm2

/-- **Lemma `lemma:K2mstrong`**: if `twistedSubgraph hM h3 T` is isomorphic to $K_{2,m}$ with
`m ≥ 2`, then `EmbeddingScheme.reembed M T` is strong if and only if `twistedSubgraph hM h3 T`
satisfies `Subgraph.IsStrongK2m` (no two vertices in any size-`2` partition class are adjacent in
`dualGraph M`). -/
theorem isStrong_reembed_iff_isStrongK2m {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V)) {m : ℕ} (hm : 2 ≤ m)
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g completeBipartiteGraph (Fin 2) (Fin m))) :
    (EmbeddingScheme.reembed M T).IsStrong ↔
      Subgraph.IsStrongK2m (twistedSubgraph hM h3 T) m := by
  constructor
  · intro hStrong
    obtain ⟨e⟩ := hIso
    refine ⟨e, not_adj_dualGraph_inl_of_isStrong hM h3 hcubic T hm e hStrong, ?_⟩
    rintro rfl a b hab
    have h01 := not_adj_dualGraph_inl_of_isStrong hM h3 hcubic T (by decide : 2 ≤ 2)
      (e.trans swapBipartite22) hStrong
    have hs0 : (e.trans swapBipartite22).symm (.inl 0) = e.symm (.inr 0) := rfl
    have hs1 : (e.trans swapBipartite22).symm (.inl 1) = e.symm (.inr 1) := rfl
    rw [hs0, hs1] at h01
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact h01
    · exact fun h ↦ h01 h.symm
    · exact absurd rfl hab
  · rintro ⟨e, hinl, hinr⟩
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    have _ : Finite M.Face := Quotient.finite _
    have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
    let H := twistedSubgraph hM h3 T
    let K := completeBipartiteGraph (Fin 2) (Fin m)
    let ρ₀ := twistedSubgraphRotMap hM h3 T
    let E₀ := dualSubgraphReembed hM h3 T
    let ρ := ρ₀.mapIso e
    let E_K := EmbeddingScheme.reembed ρ Set.univ
    have hρ : ρ.IsSpherical := (twistedSubgraphRotMap_isSpherical hM h3 T).mapIso e
    let ed := RotationMap.isoDartEquiv e
    let es : H.coe.Dart × Bool ≃ K.Dart × Bool :=
      { toFun := fun q ↦ (ed q.1, q.2)
        invFun := fun q ↦ (ed.symm q.1, q.2)
        left_inv := fun ⟨x, b⟩ ↦ Prod.ext (ed.symm_apply_apply x) rfl
        right_inv := fun ⟨x, b⟩ ↦ Prod.ext (ed.apply_symm_apply x) rfl }
    have hed_symm : ∀ x, ed x.symm = (ed x).symm := fun _ ↦ Dart.ext _ _ rfl
    have hstep : ∀ q, es (E₀.faceStep q) = E_K.faceStep (es q) := by
      rintro ⟨x, _ | _⟩
      · change (ed ((E₀.faceStep (x, false)).1), (E₀.faceStep (x, false)).2) =
          E_K.faceStep (ed x, false)
        rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.faceStep_apply,
          dualSubgraphReembed_rotMap, dualSubgraphReembed_sig,
          EmbeddingScheme.reembed_rotMap, EmbeddingScheme.signedRot_false,
          EmbeddingScheme.signedRot_false, ← hed_symm x,
          (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _)]
        exact Prod.ext (mapIso_rot_inv_apply e ρ₀ x.symm).symm rfl
      · change (ed ((E₀.faceStep (x, true)).1), (E₀.faceStep (x, true)).2) =
          E_K.faceStep (ed x, true)
        have hrot : ρ.rot (ed x).symm = ed (ρ₀.rot x.symm) := by
          rw [← hed_symm x]
          change ed (ρ₀.rot (ed.symm (ed x.symm))) = _
          rw [ed.symm_apply_apply]
        rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.faceStep_apply,
          dualSubgraphReembed_rotMap, dualSubgraphReembed_sig,
          EmbeddingScheme.reembed_rotMap, EmbeddingScheme.signedRot_true,
          EmbeddingScheme.signedRot_true, hrot,
          (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _)]
    have hiter : ∀ (k : ℕ) (q), es ((E₀.faceStep^[k]) q) = (E_K.faceStep^[k]) (es q) :=
      fun k q ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
    have hstate : ∀ (q) (k : ℕ), es (E₀.faceWalkState q k) = E_K.faceWalkState (es q) k :=
      fun q k ↦ by
        change es ((E₀.faceStep ^ k) q) = (E_K.faceStep ^ k) (es q)
        rw [Perm.coe_pow, Perm.coe_pow, hiter]
    have hlen : ∀ q, E₀.faceWalkLen q = E_K.faceWalkLen (es q) := fun q ↦ by
      change Function.minimalPeriod E₀.faceStep q = Function.minimalPeriod E_K.faceStep (es q)
      rw [Function.minimalPeriod_eq_minimalPeriod_iff]
      intro n
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter n q, es.injective.eq_iff]
    have hdegK : ∀ w : Fin 2 ⊕ Fin m, 2 ≤ K.degree w := fun w ↦ by
      rcases w with _ | _
      · simp [K]; omega
      · simp [K]
    have hdartK : Fintype.card K.Dart =
        4 * (Fintype.card (Fin 2 ⊕ Fin m) -
          Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 K))) := by
      rw [card_dart_completeBipartiteGraph_two, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, finrank_range_laplacianZMod2_completeBipartiteGraph_two (by omega)]
      omega
    have h4cyc := allTwisted_faceWalkLen_four_and_isFacialCycle hdegK hdartK ρ hρ
    have hsimple : ∀ r, E₀.IsEdgeSimpleFace r := by
      intro r
      rw [EmbeddingScheme.isEdgeSimpleFace_def]
      intro i₁ i₂ hed
      dsimp only at hed
      have hspec := (h4cyc (es r)).2.isEdgeSimpleFace
      rw [EmbeddingScheme.isEdgeSimpleFace_def] at hspec
      have hedge_K : E_K.faceWalkEdge (es r) i₁.1 = E_K.faceWalkEdge (es r) i₂.1 := by
        have hs1 : (E_K.faceWalkState (es r) i₁.1).1 = ed (E₀.faceWalkState r i₁.1).1 :=
          (congrArg Prod.fst (hstate r i₁.1)).symm
        have hs2 : (E_K.faceWalkState (es r) i₂.1).1 = ed (E₀.faceWalkState r i₂.1).1 :=
          (congrArg Prod.fst (hstate r i₂.1)).symm
        change ((E_K.faceWalkState (es r) i₁.1).1).edge = ((E_K.faceWalkState (es r) i₂.1).1).edge
        rw [hs1, hs2]
        change Sym2.map e (E₀.faceWalkEdge r i₁.1) = Sym2.map e (E₀.faceWalkEdge r i₂.1)
        rw [hed]
      exact Fin.cast_injective (hlen r) (hspec hedge_K)
    rw [isStrong_reembed_iff_visitedEdges_pairwiseDisjoint hM h3 T hcubic hsimple]
    intro r i₁ i₂ hne
    set q₁ := E₀.faceWalkState r i₁.1
    set q₂ := E₀.faceWalkState r i₂.1
    have hlen4 : E_K.faceWalkLen (es r) = 4 := (h4cyc (es r)).1
    have hlen4_0 : E₀.faceWalkLen r = 4 := (hlen r).trans hlen4
    have hcyc_def := (EmbeddingScheme.isFacialCycle_def E_K (es r)).mp (h4cyc (es r)).2
    have hsnd_eq : ∀ k : ℕ, (E_K.faceWalkState (es r) k).1.snd =
        E_K.faceWalkVert (es r) ((k + 1) % E_K.faceWalkLen (es r)) := fun k ↦ by
      have h1 := E_K.fst_faceStep_fst (E_K.faceWalkState (es r) k)
      rw [← E_K.faceWalkState_succ] at h1
      rw [← h1]
      change ((E_K.faceStep ^ (k + 1)) (es r)).1.fst =
        ((E_K.faceStep ^ ((k + 1) % Function.minimalPeriod E_K.faceStep (es r))) (es r)).1.fst
      rw [Perm.coe_pow, Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]
    have hne_es_snd : (es q₁).1.snd ≠ (es q₂).1.snd := by
      rw [hstate r i₁.1, hstate r i₂.1, hsnd_eq i₁.1, hsnd_eq i₂.1]
      intro heq
      have hinj := @hcyc_def.2
        ⟨(i₁.1 + 1) % E_K.faceWalkLen (es r), Nat.mod_lt _ (E_K.faceWalkLen_pos _)⟩
        ⟨(i₂.1 + 1) % E_K.faceWalkLen (es r), Nat.mod_lt _ (E_K.faceWalkLen_pos _)⟩ heq
      let a := i₁.1
      let b := i₂.1
      have hmod_eq : (a + 1) % E_K.faceWalkLen (es r) = (b + 1) % E_K.faceWalkLen (es r) :=
        congrArg Fin.val hinj
      have ha : a < 4 := hlen4_0 ▸ i₁.2
      have hb : b < 4 := hlen4_0 ▸ i₂.2
      have hab : a ≠ b := Fin.val_ne_of_ne hne
      rw [hlen4] at hmod_eq; omega
    have hne_q_snd : q₁.1.snd.1 ≠ q₂.1.snd.1 := fun h ↦
      hne_es_snd (congrArg e (Subtype.ext h))
    by_cases hadjK : K.Adj (es q₁).1.snd (es q₂).1.snd
    · exact not_mem_visitedEdges_both_of_adj hM h3 T hne_q_snd (e.map_rel_iff.mp hadjK)
    · intro x hx₁ hx₂
      rcases hs1 : (es q₁).1.snd with a₁ | b₁ <;> rcases hs2 : (es q₂).1.snd with a₂ | b₂
      · have ha_ne : a₁ ≠ a₂ := fun h ↦ hne_es_snd (hs1.trans (h ▸ hs2.symm))
        have hq1_eq : q₁.1.snd = e.symm (.inl a₁) := e.injective ((e.apply_symm_apply _).symm ▸ hs1)
        have hq2_eq : q₂.1.snd = e.symm (.inl a₂) := e.injective ((e.apply_symm_apply _).symm ▸ hs2)
        have hadj_dual := adj_dualGraph_of_mem_visitedEdges_both hM h3 T hne_q_snd hx₁ hx₂
        rw [hq1_eq, hq2_eq] at hadj_dual
        fin_cases a₁ <;> fin_cases a₂
        · exact ha_ne rfl
        · exact hinl hadj_dual
        · exact hinl hadj_dual.symm
        · exact ha_ne rfl
      · exact hadjK (by rw [hs1, hs2]; simp [K])
      · exact hadjK (by rw [hs1, hs2]; simp [K])
      · have hb_ne : b₁ ≠ b₂ := fun h ↦ hne_es_snd (hs1.trans (h ▸ hs2.symm))
        by_cases hm2 : m = 2
        · have hq1_eq : q₁.1.snd = e.symm (.inr b₁) :=
            e.injective ((e.apply_symm_apply _).symm ▸ hs1)
          have hq2_eq : q₂.1.snd = e.symm (.inr b₂) :=
            e.injective ((e.apply_symm_apply _).symm ▸ hs2)
          have hadj_dual := adj_dualGraph_of_mem_visitedEdges_both hM h3 T hne_q_snd hx₁ hx₂
          rw [hq1_eq, hq2_eq] at hadj_dual
          exact hinr hm2 b₁ b₂ hb_ne hadj_dual
        · have hm3 : 3 ≤ m := by omega
          have hconnH : H.coe.Connected :=
            (e.isVertexConnected_iff.mp (completeBipartiteGraph_two_twoConnected hm)).connected
              (by decide)
          have hcf0 := dualCornerSectorFace_eq_of_mem_visitedEdges hM h3 T
            (hconnH q₁.1.snd q₂.1.snd) hx₁ hx₂
          have hcf_iff : ∀ u v, modelCornerFace ρ (es u) = modelCornerFace ρ (es v) ↔
              dualCornerSectorFace hM h3 T u = dualCornerSectorFace hM h3 T v := by
            rintro ⟨d₁, _ | _⟩ ⟨d₂, _ | _⟩
            · change (ρ₀.mapIso e).faceOf (ed d₁).symm = (ρ₀.mapIso e).faceOf (ed d₂).symm ↔
                ρ₀.faceOf d₁.symm = ρ₀.faceOf d₂.symm
              rw [← hed_symm d₁, ← hed_symm d₂]
              exact mapIso_faceOf_eq_iff e ρ₀ d₁.symm d₂.symm
            · change (ρ₀.mapIso e).faceOf (ed d₁).symm = (ρ₀.mapIso e).faceOf (ed d₂) ↔
                ρ₀.faceOf d₁.symm = ρ₀.faceOf d₂
              rw [← hed_symm d₁]
              exact mapIso_faceOf_eq_iff e ρ₀ d₁.symm d₂
            · change (ρ₀.mapIso e).faceOf (ed d₁) = (ρ₀.mapIso e).faceOf (ed d₂).symm ↔
                ρ₀.faceOf d₁ = ρ₀.faceOf d₂.symm
              rw [← hed_symm d₂]
              exact mapIso_faceOf_eq_iff e ρ₀ d₁ d₂.symm
            · change (ρ₀.mapIso e).faceOf (ed d₁) = (ρ₀.mapIso e).faceOf (ed d₂) ↔
                ρ₀.faceOf d₁ = ρ₀.faceOf d₂
              exact mapIso_faceOf_eq_iff e ρ₀ d₁ d₂
          have hcfK : modelCornerFace ρ (es q₁) = modelCornerFace ρ (es q₂) :=
            (hcf_iff q₁ q₂).mpr hcf0
          have htwo_rel : es q₂ = (E_K.faceStep^[2]) (es q₁) ∨
              es q₁ = (E_K.faceStep^[2]) (es q₂) := by
            have hi1 : i₁.1 < 4 := hlen4_0 ▸ i₁.2
            have hi2 : i₂.1 < 4 := hlen4_0 ▸ i₂.2
            have hab : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hne
            have hstep_not_inr : ∀ p : K.Dart × Bool, ∀ c₁ c₂ : Fin m,
                p.1.snd = .inr c₁ → (E_K.faceStep p).1.snd ≠ .inr c₂ := fun p c₁ c₂ hp hc ↦ by
              have hf : (E_K.faceStep p).1.fst = .inr c₁ := (E_K.fst_faceStep_fst p).trans hp
              have hadj := (E_K.faceStep p).1.adj
              rw [hf, hc] at hadj; simp at hadj
            have hper4_K : ∀ p : K.Dart × Bool,
                E_K.faceStep.SameCycle (es r) p → (E_K.faceStep^[4]) p = p := fun p hsc ↦ by
              have hlen_p : Function.minimalPeriod E_K.faceStep p = 4 :=
                (h4cyc p).1
              rw [← hlen_p]; exact Function.iterate_minimalPeriod
            have hst_eq : ∀ k : ℕ, es (E₀.faceWalkState r k) = (E_K.faceStep^[k]) (es r) :=
              fun k ↦ by
                rw [hstate r k]
                change (E_K.faceStep ^ k) (es r) = (E_K.faceStep^[k]) (es r)
                rw [Perm.coe_pow]
            have hq1_it : es q₁ = (E_K.faceStep^[i₁.1]) (es r) := hst_eq i₁.1
            have hq2_it : es q₂ = (E_K.faceStep^[i₂.1]) (es r) := hst_eq i₂.1
            have hsc1 : E_K.faceStep.SameCycle (es r) (es q₁) :=
              ⟨(i₁.1 : ℤ), by rw [zpow_natCast, Perm.coe_pow, ← hq1_it]⟩
            have hsc2 : E_K.faceStep.SameCycle (es r) (es q₂) :=
              ⟨(i₂.1 : ℤ), by rw [zpow_natCast, Perm.coe_pow, ← hq2_it]⟩
            have hne_step1 : es q₂ ≠ E_K.faceStep (es q₁) := fun h ↦
              hstep_not_inr (es q₁) b₁ b₂ hs1 (h ▸ hs2)
            have hne_step2 : es q₁ ≠ E_K.faceStep (es q₂) := fun h ↦
              hstep_not_inr (es q₂) b₂ b₁ hs2 (h ▸ hs1)
            rcases (show i₁.1 = 0 ∨ i₁.1 = 1 ∨ i₁.1 = 2 ∨ i₁.1 = 3 by omega) with
                h1 | h1 | h1 | h1 <;>
              rcases (show i₂.1 = 0 ∨ i₂.1 = 1 ∨ i₂.1 = 2 ∨ i₂.1 = 3 by omega) with
                h2 | h2 | h2 | h2
            · omega
            · exfalso; apply hne_step1; rw [hq1_it, hq2_it, h1, h2]; rfl
            · left; rw [hq1_it, hq2_it, h1, h2]; rfl
            · exfalso; apply hne_step2
              rw [hq1_it, hq2_it, h1, h2, Function.iterate_zero_apply]
              exact (hper4_K (es r) (Perm.SameCycle.refl _ _)).symm
            · exfalso; apply hne_step2; rw [hq1_it, hq2_it, h1, h2]; rfl
            · omega
            · exfalso; apply hne_step1; rw [hq1_it, hq2_it, h1, h2]; rfl
            · left; rw [hq1_it, hq2_it, h1, h2]; rfl
            · right; rw [hq1_it, hq2_it, h1, h2]; rfl
            · exfalso; apply hne_step2; rw [hq1_it, hq2_it, h1, h2]; rfl
            · omega
            · exfalso; apply hne_step1; rw [hq1_it, hq2_it, h1, h2]; rfl
            · exfalso; apply hne_step1
              rw [hq1_it, hq2_it, h1, h2, Function.iterate_zero_apply]
              exact (hper4_K (es r) (Perm.SameCycle.refl _ _)).symm
            · right; rw [hq1_it, hq2_it, h1, h2]; rfl
            · exfalso; apply hne_step2; rw [hq1_it, hq2_it, h1, h2]; rfl
            · omega
          rcases htwo_rel with hrel | hrel
          · rw [hrel] at hcfK
            exact modelCornerFace_ne_two_step_inr hm3 ρ hρ (es q₁) hs1 hcfK
          · rw [hrel] at hcfK
            exact modelCornerFace_ne_two_step_inr hm3 ρ hρ (es q₂) hs2 hcfK.symm

/-- Forward direction of Lemma `lemma:K2mstrong`: if `twistedSubgraph hM h3 T` satisfies
`Subgraph.IsStrongK2m` for `m ≥ 2`, then `EmbeddingScheme.reembed M T` is strong. -/
theorem isStrong_reembed_of_isStrongK2m {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V)) {m : ℕ} (hm : 2 ≤ m)
    (hS : Subgraph.IsStrongK2m (twistedSubgraph hM h3 T) m) :
    (EmbeddingScheme.reembed M T).IsStrong := by
  obtain ⟨e, he⟩ := hS
  exact (isStrong_reembed_iff_isStrongK2m hM h3 hcubic T hm ⟨e⟩).mpr ⟨e, he⟩

/-! ### 3. Complete Torus Strongness Characterization -/

/-- Complete torus strongness characterization: `EmbeddingScheme.reembed M T` is a strong
embedding on the torus if and only if `twistedSubgraph hM h3 T` satisfies `Subgraph.IsStrongTorus`
($K_{2,2,2}$ or strong $K_{2,2m}$ for $m \ge 1$). -/
theorem reembed_isOnTorus_and_isStrong_iff_isStrongTorus {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical)
    (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V)) :
    (EmbeddingScheme.reembed M T).IsOnTorus ∧ (EmbeddingScheme.reembed M T).IsStrong ↔
      Subgraph.IsStrongTorus (twistedSubgraph hM h3 T) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have _ : Fintype (twistedSubgraph hM h3 T).verts := Fintype.ofFinite _
  rw [reembed_isOnTorus_iff_isEnamiTorus hM h3 T]
  constructor
  · rintro ⟨hEnami, hStrong⟩
    rw [Subgraph.isEnamiTorus_iff] at hEnami
    rw [Subgraph.isStrongTorus_iff]
    rcases hEnami with h222 | ⟨m, hm, h2m⟩ | ⟨m, hm, h11⟩
    · exact Or.inl h222
    · exact Or.inr ⟨m, hm,
        (isStrong_reembed_iff_isStrongK2m hM h3 hcubic T (by omega) h2m).mp hStrong⟩
    · exact (not_isStrong_of_degree_one_or_K11m hM h3 T
        (Or.inr ⟨2 * m - 1, by omega, h11⟩) hStrong).elim
  · intro hT
    refine ⟨hT.isEnamiTorus, ?_⟩
    rw [Subgraph.isStrongTorus_iff] at hT
    rcases hT with h222 | ⟨m, hm, h2m⟩
    · exact isStrong_reembed_of_completeTripartiteGraph_222 hM h3 hcubic T h222
    · exact isStrong_reembed_of_isStrongK2m hM h3 hcubic T (by omega) h2m

end Papers.arxiv_2407_17972
