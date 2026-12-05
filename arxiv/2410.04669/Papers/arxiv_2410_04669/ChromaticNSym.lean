module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04669.Defs
public import PaperLib.Combinatorics.NoncommSymmetricFunction.PowerSumBasis

/-!
# Construction and Well-Definedness of $\mathbf{X}_D \in \mathrm{NSym}$ (`arXiv:2410.04669v1`)

This module formalizes the core construction and label-invariance theorem of Section 3.1
("Construction and well-definedness") of John M. Campbell, *"A lift of chromatic symmetric functions
to $\textsf{NSym}$"* (`arXiv:2410.04669v1`):

1. **Induced composition $\alpha^>_D(S)$** (Definition 3):
   `alphaComp`, `map_val_alphaComp`, `compWeight_alphaComp`, and `partitionOfComp_alphaComp`.
2. **Label-invariance theorem** (Theorem 1):
   `alphaComp_eq_of_linearOrder`, proving that any two linear orderings of $V(D)$ induce the exact
   same strong composition $\alpha_D(S)$, yielding the canonical `alpha D S`.
3. **Chromatic noncommutative symmetric function $\mathbf{X}_D$** (Definition 4, Eq.
`\eqref{displayXD}`):
   `chromaticNSym` defined as $\sum_{S \subseteq E(D)} (-1)^{|S|} \Psi_{\alpha_D(S)}$, together with
   weight homogeneity (`isHomogeneous_chromaticNSym`), base-change compatibility
   (`map_chromaticNSym`), and digraph-isomorphism invariance (`iso_chromaticNSym_eq`).

## Main declarations

- `Papers.arxiv_2410_04669.alphaComp`, `Papers.arxiv_2410_04669.map_val_alphaComp`,
  `Papers.arxiv_2410_04669.insertionSort_componentTuple_eq_sort`,
  `Papers.arxiv_2410_04669.map_val_alphaComp_perm_componentTuple`,
  `Papers.arxiv_2410_04669.compWeight_alphaComp`,
  `Papers.arxiv_2410_04669.partitionOfComp_alphaComp`
- `Papers.arxiv_2410_04669.alphaComp_eq_of_linearOrder`
- `Papers.arxiv_2410_04669.alpha`, `Papers.arxiv_2410_04669.alpha_def`,
  `Papers.arxiv_2410_04669.alpha_eq_alphaComp`,
  `Papers.arxiv_2410_04669.compWeight_alpha`, `Papers.arxiv_2410_04669.partitionOfComp_alpha`
- `Papers.arxiv_2410_04669.chromaticNSym`, `Papers.arxiv_2410_04669.chromaticNSym_def`,
  `Papers.arxiv_2410_04669.chromaticNSym_eq_sum_alphaComp`,
  `Papers.arxiv_2410_04669.isHomogeneous_chromaticNSym`,
  `Papers.arxiv_2410_04669.map_chromaticNSym`,
  `Papers.arxiv_2410_04669.iso_chromaticNSym_eq`

## Source correspondence

- `main.tex` (`arXiv:2410.04669v1`), Section 3.1:
  - Definition 3 (`\label{definitionalpha}`, `\eqref{alphaSlambdaorder}`, `main.tex:394-429`):
    `alphaComp`, `insertionSort_componentTuple_eq_sort`, `map_val_alphaComp_perm_componentTuple`.
  - Theorem 1 (`\label{theoremalphadefined}`, `main.tex:452-486`): `alphaComp_eq_of_linearOrder`,
    `alpha`.
  - Definition 4 (`\label{definitionXD}`, `\eqref{displayXD}`, `main.tex:531-536`):
    `chromaticNSym`, `iso_chromaticNSym_eq`.

## Formalization Notes

- Definition 3 (`main.tex:420-422`) omits $\mathrm{td}\,C_j = \mathrm{td}\,C_k$ in clause 3;
  `alphaComp` uses the repaired order `compLe` from `Defs.lean` and `Errata.lean`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_04669

open Digraph Finset NSym

section ChromaticNSymConstruction

variable {V : Type*} [Fintype V]

/-- **Definition 3** (`\label{definitionalpha}`, `main.tex:394-429`, with repaired tie-breaking):
the strong composition $\alpha_D^{>}(S) \vDash |V|$ obtained by ordering the connected components of
`(V, S)` under `compLe D` (decreasing total degree, then decreasing cardinality, then reverse
lexicographic order under `>`) and recording their cardinalities as a list of positive integers. -/
noncomputable def alphaComp [LinearOrder V] (D : Digraph V) (S : Finset (V × V)) : List ℕ+ := by
  classical
  let _ := isTrans_compLe D
  let _ := stdAntisymm_compLe D
  let _ := stdTotal_compLe D
  exact ((componentFinsets (spanningSimpleGraph S)).sort (compLe D)).pmap
    (fun C (hC : 0 < C.card) ↦ (⟨C.card, hC⟩ : ℕ+))
    (fun C hC ↦ by
      have hperm := @Finset.sort_perm_toList (Finset V) (componentFinsets (spanningSimpleGraph S))
        (compLe D) (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D)
        (stdTotal_compLe D)
      have hmem : C ∈ componentFinsets (spanningSimpleGraph S) :=
        Finset.mem_toList.mp (hperm.subset hC)
      exact card_pos_of_mem_componentFinsets hmem)

/-- Characterization of `alphaComp D S` mapped to `ℕ`. -/
theorem map_val_alphaComp [LinearOrder V] (D : Digraph V) (S : Finset (V × V)) :
    (alphaComp D S).map PNat.val =
      (@Finset.sort (Finset V) (componentFinsets (spanningSimpleGraph S)) (compLe D)
        (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)).map
        Finset.card := by
  classical
  let _ := isTrans_compLe D
  let _ := stdAntisymm_compLe D
  let _ := stdTotal_compLe D
  rw [alphaComp]
  have hpmap : ∀ (l : List (Finset V)) (hl : ∀ C ∈ l, 0 < C.card),
      (l.pmap (fun C (hC : 0 < C.card) ↦ (⟨C.card, hC⟩ : ℕ+)) hl).map PNat.val =
        l.map Finset.card := by
    intro l hl
    induction l with
    | nil => rfl
    | cons C t ih =>
      simp only [List.pmap_cons, List.map_cons]
      exact congrArg (C.card :: ·) (ih _)
  exact hpmap _ _

/-- **Definition 3 via Definition 2** (`\label{definitionalpha}`, `\eqref{alphaSlambdaorder}`,
`main.tex:399-406`): sorting `componentTuple S` (from Definition 2) by `compLe D` yields the exact
component order of `alphaComp D S`. -/
theorem insertionSort_componentTuple_eq_sort [LinearOrder V] (D : Digraph V)
    (S : Finset (V × V)) :
    @List.insertionSort (Finset V) (compLe D) (Classical.decRel _) (componentTuple S) =
      @Finset.sort (Finset V) (componentFinsets (spanningSimpleGraph S)) (compLe D)
        (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D) := by
  classical
  have hperm1 : (@List.insertionSort (Finset V) (compLe D) (Classical.decRel _)
      (componentTuple S)).Perm (componentFinsets (spanningSimpleGraph S)).toList :=
    (@List.perm_insertionSort (Finset V) (compLe D) (Classical.decRel _)
      (componentTuple S)).trans (componentTuple_perm_componentFinsets S)
  have hperm2 := @Finset.sort_perm_toList (Finset V) (componentFinsets (spanningSimpleGraph S))
    (compLe D) (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
  exact (hperm1.trans hperm2.symm).eq_of_pairwise
    (fun _ _ _ _ ↦ compLe_antisymm D)
    (@List.pairwise_insertionSort (Finset V) (compLe D) (Classical.decRel _) (stdTotal_compLe D)
      (isTrans_compLe D) (componentTuple S))
    (@Finset.pairwise_sort (Finset V) (componentFinsets (spanningSimpleGraph S)) (compLe D)
      (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D))

/-- `alphaComp D S` permutes the component cardinalities `(componentTuple S).map Finset.card` from
Definition 2 (`\eqref{alphaSlambdaorder}`, `main.tex:401-406`). -/
theorem map_val_alphaComp_perm_componentTuple [LinearOrder V] (D : Digraph V)
    (S : Finset (V × V)) :
    ((alphaComp D S).map PNat.val).Perm ((componentTuple S).map Finset.card) := by
  classical
  rw [map_val_alphaComp, ← insertionSort_componentTuple_eq_sort D S]
  exact (@List.perm_insertionSort (Finset V) (compLe D) (Classical.decRel _)
    (componentTuple S)).map Finset.card

/-- `alphaComp D S` is a strong composition of `Fintype.card V`. -/
@[simp, grind =] theorem compWeight_alphaComp [LinearOrder V] (D : Digraph V)
    (S : Finset (V × V)) :
    compWeight (alphaComp D S) = Fintype.card V := by
  classical
  rw [compWeight_def, map_val_alphaComp]
  have hperm :
      (@Finset.sort (Finset V) (componentFinsets (spanningSimpleGraph S)) (compLe D)
          (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)).Perm
        (componentFinsets (spanningSimpleGraph S)).toList :=
    @Finset.sort_perm_toList (Finset V) (componentFinsets (spanningSimpleGraph S)) (compLe D)
      (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
  rw [(hperm.map Finset.card).sum_eq]
  change ((componentFinsets (spanningSimpleGraph S)).toList.map Finset.card).sum = Fintype.card V
  rw [← Multiset.sum_coe]
  have hcoe : (↑(componentFinsets (spanningSimpleGraph S)).toList : Multiset (Finset V)) =
      (componentFinsets (spanningSimpleGraph S)).val := Finset.coe_toList _
  rw [← Multiset.map_coe, hcoe,
    ← Finset.sum_eq_multiset_sum (componentFinsets (spanningSimpleGraph S))]
  exact sum_card_componentFinsets (spanningSimpleGraph S)

/-- Forgetting the order of `alphaComp D S` recovers `componentPartition (spanningSimpleGraph S)`.
-/
theorem partitionOfComp_alphaComp [LinearOrder V] (D : Digraph V)
    (S : Finset (V × V)) :
    (partitionOfComp (alphaComp D S)).parts =
      (SimpleGraph.componentPartition (spanningSimpleGraph S)).parts := by
  classical
  rw [partitionOfComp_parts, map_val_alphaComp]
  have hperm :
      (@Finset.sort (Finset V) (componentFinsets (spanningSimpleGraph S)) (compLe D)
          (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)).Perm
        (componentFinsets (spanningSimpleGraph S)).toList :=
    @Finset.sort_perm_toList (Finset V) (componentFinsets (spanningSimpleGraph S)) (compLe D)
      (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
  rw [Multiset.coe_eq_coe.mpr (hperm.map Finset.card)]
  change (Multiset.ofList ((componentFinsets (spanningSimpleGraph S)).toList.map Finset.card)) = _
  rw [← Multiset.map_coe, Finset.coe_toList, map_card_componentFinsets_eq_partition]

/-- **Theorem 1** (`\label{theoremalphadefined}`, `main.tex:452-455`):
for any digraph $D$ on a finite vertex set $V$ and any $S \subseteq E(D)$, any two linear
orderings of $V$ produce the exact same integer composition $\alpha_D(S)$. -/
theorem alphaComp_eq_of_linearOrder (D : Digraph V) (S : Finset (V × V))
    (h1 : LinearOrder V) (h2 : LinearOrder V) :
    @alphaComp V _ h1 D S = @alphaComp V _ h2 D S := by
  classical
  let sComp := componentFinsets (spanningSimpleGraph S)
  let l₁ := @Finset.sort (Finset V) sComp (@compLe V _ h1 D)
    (Classical.decRel _) (@isTrans_compLe V _ h1 D) (@stdAntisymm_compLe V _ h1 D)
    (@stdTotal_compLe V _ h1 D)
  let l₂ := @Finset.sort (Finset V) sComp (@compLe V _ h2 D)
    (Classical.decRel _) (@isTrans_compLe V _ h2 D) (@stdAntisymm_compLe V _ h2 D)
    (@stdTotal_compLe V _ h2 D)
  let key : Finset V → ℤ × ℤ := fun C ↦ (subsetTotalDegree D C, (C.card : ℤ))
  let pairLe : ℤ × ℤ → ℤ × ℤ → Prop := fun p₁ p₂ ↦ p₂.1 < p₁.1 ∨ (p₁.1 = p₂.1 ∧ p₂.2 ≤ p₁.2)
  have hp_antisymm : ∀ p₁ p₂ : ℤ × ℤ, pairLe p₁ p₂ → pairLe p₂ p₁ → p₁ = p₂ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (h12 | ⟨h12, hb12⟩) (h21 | ⟨h21, hb21⟩)
    · omega
    · omega
    · omega
    · ext <;> [exact h12; exact le_antisymm hb21 hb12]
  have hle_key : ∀ (h : LinearOrder V) {C₁ C₂ : Finset V},
      @compLe V _ h D C₁ C₂ → pairLe (key C₁) (key C₂) := by
    intro h C₁ C₂ hle
    rw [@compLe_def V _ h D C₁ C₂, @compRel_def V _ h D C₁ C₂] at hle
    rcases hle with (htd | ⟨htd, hcard⟩ | ⟨htd, hcard, _⟩) | rfl
    · exact Or.inl htd
    · exact Or.inr ⟨htd, Int.ofNat_le.mpr hcard.le⟩
    · exact Or.inr ⟨htd, Int.ofNat_le.mpr hcard.symm.le⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
  have hp1 : l₁.Pairwise (fun A B ↦ pairLe (key A) (key B)) := by
    have hs : l₁.Pairwise (@compLe V _ h1 D) :=
      @Finset.pairwise_sort (Finset V) sComp (@compLe V _ h1 D) (Classical.decRel _)
        (@isTrans_compLe V _ h1 D) (@stdAntisymm_compLe V _ h1 D) (@stdTotal_compLe V _ h1 D)
    exact hs.imp fun {a b} hab ↦ hle_key h1 hab
  have hp2 : l₂.Pairwise (fun A B ↦ pairLe (key A) (key B)) := by
    have hs : l₂.Pairwise (@compLe V _ h2 D) :=
      @Finset.pairwise_sort (Finset V) sComp (@compLe V _ h2 D) (Classical.decRel _)
        (@isTrans_compLe V _ h2 D) (@stdAntisymm_compLe V _ h2 D) (@stdTotal_compLe V _ h2 D)
    exact hs.imp fun {a b} hab ↦ hle_key h2 hab
  have hperm1 : l₁.Perm sComp.toList :=
    @Finset.sort_perm_toList (Finset V) sComp (@compLe V _ h1 D) (Classical.decRel _)
      (@isTrans_compLe V _ h1 D) (@stdAntisymm_compLe V _ h1 D) (@stdTotal_compLe V _ h1 D)
  have hperm2 : l₂.Perm sComp.toList :=
    @Finset.sort_perm_toList (Finset V) sComp (@compLe V _ h2 D) (Classical.decRel _)
      (@isTrans_compLe V _ h2 D) (@stdAntisymm_compLe V _ h2 D) (@stdTotal_compLe V _ h2 D)
  have hperm12 : l₁.Perm l₂ := hperm1.trans hperm2.symm
  have hperm_key : (l₁.map key).Perm (l₂.map key) := hperm12.map key
  have hkey_eq : l₁.map key = l₂.map key :=
    hperm_key.eq_of_pairwise (fun _ _ _ _ ↦ hp_antisymm _ _)
      (List.pairwise_map.mpr hp1) (List.pairwise_map.mpr hp2)
  have hcard_eq : l₁.map Finset.card = l₂.map Finset.card := by
    have h2 := congrArg (List.map fun p : ℤ × ℤ ↦ p.2.toNat) hkey_eq
    simpa [List.map_map, Function.comp_def, key] using h2
  have hmap_val : (@alphaComp V _ h1 D S).map PNat.val =
      (@alphaComp V _ h2 D S).map PNat.val := by
    rw [@map_val_alphaComp V _ h1 D S, @map_val_alphaComp V _ h2 D S]
    exact hcard_eq
  exact List.map_injective_iff.mpr PNat.coe_injective hmap_val

/-- Choosing an arbitrary linear ordering via `WellOrderingRel` produces the canonical,
label-independent composition `alphaComp`. -/
noncomputable def alpha (D : Digraph V) (S : Finset (V × V)) : List ℕ+ := by
  let lo : LinearOrder V := @IsWellOrder.linearOrder V WellOrderingRel _
  exact @alphaComp V _ lo D S

/-- Definitional expansion of `alpha` in terms of `WellOrderingRel`. -/
theorem alpha_def (D : Digraph V) (S : Finset (V × V)) :
    alpha D S = @alphaComp V _ (@IsWellOrder.linearOrder V WellOrderingRel _) D S := by
  rw [alpha]

theorem alpha_eq_alphaComp [LinearOrder V] (D : Digraph V) (S : Finset (V × V)) :
    alpha D S = alphaComp D S := by
  rw [alpha_def]
  let lo : LinearOrder V := @IsWellOrder.linearOrder V WellOrderingRel _
  exact alphaComp_eq_of_linearOrder D S lo _

@[simp, grind =] theorem compWeight_alpha (D : Digraph V) (S : Finset (V × V)) :
    compWeight (alpha D S) = Fintype.card V := by
  classical
  let lo : LinearOrder V := @IsWellOrder.linearOrder V WellOrderingRel _
  rw [alpha_def]
  exact @compWeight_alphaComp V _ lo D S

/-- Forgetting the order of `alpha D S` recovers `componentPartition (spanningSimpleGraph S)`. -/
theorem partitionOfComp_alpha (D : Digraph V) (S : Finset (V × V)) :
    (partitionOfComp (alpha D S)).parts =
      (SimpleGraph.componentPartition (spanningSimpleGraph S)).parts := by
  classical
  let lo : LinearOrder V := @IsWellOrder.linearOrder V WellOrderingRel _
  rw [alpha_def]
  exact @partitionOfComp_alphaComp V _ lo D S

/-- **Definition 4** (`\label{definitionXD}`, `main.tex:531-536`, Eq. `\eqref{displayXD}`):
the chromatic noncommutative symmetric function of a finite digraph $D$ over a commutative ring $R$,
$$\mathbf{X}_D := \sum_{S \subseteq E(D)} (-1)^{|S|} \Psi_{\alpha_D(S)} \in \mathrm{NSym}(R).$$ -/
noncomputable def chromaticNSym (R : Type*) [CommRing R] (D : Digraph V) : NSym R :=
  ∑ S ∈ (arcFinset D).powerset, ((-1 : R) ^ S.card) • PsiBasis (alpha D S)

/-- Definitional expansion of `chromaticNSym`. -/
theorem chromaticNSym_def (R : Type*) [CommRing R] (D : Digraph V) :
    chromaticNSym R D =
      ∑ S ∈ (arcFinset D).powerset, ((-1 : R) ^ S.card) • PsiBasis (alpha D S) := (rfl)

/-- Equivalent formula for `chromaticNSym R D` using any explicit linear order `[LinearOrder V]`. -/
theorem chromaticNSym_eq_sum_alphaComp (R : Type*) [CommRing R] [LinearOrder V] (D : Digraph V) :
    chromaticNSym R D =
      ∑ S ∈ (arcFinset D).powerset, ((-1 : R) ^ S.card) • PsiBasis (alphaComp D S) := by
  rw [chromaticNSym_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [alpha_eq_alphaComp D S]

/-- `chromaticNSym R D` is homogeneous of weight `Fintype.card V`. -/
theorem isHomogeneous_chromaticNSym (R : Type*) [CommRing R] (D : Digraph V) :
    NSym.IsHomogeneous (Fintype.card V) (chromaticNSym R D) := by
  rw [chromaticNSym_def]
  refine NSym.IsHomogeneous.sum _ _ _ fun S _ ↦ ?_
  have h := NSym.isHomogeneous_PsiBasis (R := R) (alpha D S)
  rw [compWeight_alpha D S] at h
  exact h.smul _

/-- Base change along a ring homomorphism preserves `chromaticNSym`. -/
@[simp] theorem map_chromaticNSym {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (D : Digraph V) :
    NSym.map φ (chromaticNSym R D) = chromaticNSym S D := by
  have hscalar : ∀ r : R, NSym.map φ (algebraMap R (NSym R) r) = algebraMap S (NSym S) (φ r) :=
    fun r ↦ by simp [NSym.map_def, MonoidAlgebra.coe_algebraMap]
  rw [chromaticNSym_def, chromaticNSym_def, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hscalar, NSym.map_PsiBasis, map_pow, map_neg,
    map_one]

/-- Isomorphic finite digraphs have equal chromatic noncommutative symmetric functions. -/
theorem iso_chromaticNSym_eq {W : Type*} [Fintype W] (R : Type*) [CommRing R]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    chromaticNSym R D = chromaticNSym R E := by
  classical
  let loW : LinearOrder W := @IsWellOrder.linearOrder W WellOrderingRel _
  let loV : LinearOrder V := @LinearOrder.lift' V W loW φ φ.injective
  have halpha_iso : ∀ S ∈ (arcFinset D).powerset,
      @alphaComp W _ loW E (S.image (Prod.map φ φ)) =
        @alphaComp V _ loV D S := by
    intro S _
    let _ := loV
    let _ := loW
    let H₁ := spanningSimpleGraph S
    let H₂ := spanningSimpleGraph (S.image (Prod.map φ φ))
    let hiso : H₁ ≃g H₂ :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          simp only [H₁, H₂, spanningSimpleGraph_adj, Finset.mem_image, Prod.exists,
            Prod.map_apply, Prod.mk.injEq]
          constructor
          · rintro ⟨(⟨x, y, hxyS, hx, hy⟩ | ⟨x, y, hxyS, hx, hy⟩), hne⟩
            · rw [← φ.injective hx, ← φ.injective hy]
              exact ⟨Or.inl hxyS, fun heq ↦ hne (hx.symm.trans ((congrArg φ heq).trans hy))⟩
            · rw [← φ.injective hx, ← φ.injective hy]
              exact ⟨Or.inr hxyS, fun heq ↦ hne (hy.symm.trans ((congrArg φ heq).trans hx))⟩
          · rintro ⟨hxyS | hxyS, hne⟩
            · exact ⟨Or.inl ⟨a, b, hxyS, rfl, rfl⟩, fun heq ↦ hne (φ.injective heq)⟩
            · exact ⟨Or.inr ⟨b, a, hxyS, rfl, rfl⟩, fun heq ↦ hne (φ.injective heq)⟩ }
    have hcoe : ∀ z : V, hiso z = φ z := fun z ↦ by
      simp [hiso, RelIso.coe_fn_toEquiv]
    have hcomp_eq : componentFinsets H₂ = (componentFinsets H₁).image (Finset.image φ) := by
      ext C
      rw [mem_componentFinsets_iff, Finset.mem_image]
      constructor
      · rintro ⟨c, hc⟩
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h v =>
          obtain ⟨u, rfl⟩ := φ.surjective v
          refine ⟨(H₁.connectedComponentMk u).supp.toFinset, ?_, ?_⟩
          · rw [mem_componentFinsets_iff]
            exact ⟨H₁.connectedComponentMk u, Set.coe_toFinset _⟩
          · ext w
            rw [Finset.mem_image]
            have hwC : w ∈ C ↔ (w : W) ∈ (C : Set W) := Iff.rfl
            rw [hwC, hc]
            simp only [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
              SimpleGraph.ConnectedComponent.eq]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rw [← hcoe x, ← hcoe u]
              exact (hiso.reachable_iff (u := x) (v := u)).mpr hx
            · intro hw
              obtain ⟨x, rfl⟩ := φ.surjective w
              rw [← hcoe x, ← hcoe u] at hw
              exact ⟨x, (hiso.reachable_iff (u := x) (v := u)).mp hw, rfl⟩
      · rintro ⟨A, hA, rfl⟩
        obtain ⟨c, hc⟩ := mem_componentFinsets_iff.mp hA
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          refine ⟨H₂.connectedComponentMk (φ u), ?_⟩
          ext w
          rw [Finset.mem_coe, Finset.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff,
            SimpleGraph.ConnectedComponent.eq]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx' : (x : V) ∈ (A : Set V) := Finset.mem_coe.mpr hx
            rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
              SimpleGraph.ConnectedComponent.eq] at hx'
            rw [← hcoe x, ← hcoe u]
            exact (hiso.reachable_iff (u := x) (v := u)).mpr hx'
          · intro hw
            obtain ⟨x, rfl⟩ := φ.surjective w
            rw [← hcoe x, ← hcoe u] at hw
            have hx : H₁.Reachable x u := (hiso.reachable_iff (u := x) (v := u)).mp hw
            refine ⟨x, Finset.mem_coe.mp ?_, rfl⟩
            rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
              SimpleGraph.ConnectedComponent.eq]
            exact hx
    let l₁ := @Finset.sort (Finset V) (componentFinsets H₁) (@compLe V _ loV D)
      (Classical.decRel _) (@isTrans_compLe V _ loV D) (@stdAntisymm_compLe V _ loV D)
      (@stdTotal_compLe V _ loV D)
    let l₂ := @Finset.sort (Finset W) (componentFinsets H₂) (@compLe W _ loW E)
      (Classical.decRel _) (@isTrans_compLe W _ loW E) (@stdAntisymm_compLe W _ loW E)
      (@stdTotal_compLe W _ loW E)
    let key : Finset W → ℤ × ℤ := fun C ↦ (subsetTotalDegree E C, (C.card : ℤ))
    let pairLe : ℤ × ℤ → ℤ × ℤ → Prop := fun p₁ p₂ ↦ p₂.1 < p₁.1 ∨ (p₁.1 = p₂.1 ∧ p₂.2 ≤ p₁.2)
    have hp_antisymm : ∀ p₁ p₂ : ℤ × ℤ, pairLe p₁ p₂ → pairLe p₂ p₁ → p₁ = p₂ := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (h12 | ⟨h12, hb12⟩) (h21 | ⟨h21, hb21⟩)
      · omega
      · omega
      · omega
      · ext <;> [exact h12; exact le_antisymm hb21 hb12]
    have hp₁ : (l₁.map (Finset.image φ)).Pairwise (fun A B ↦ pairLe (key A) (key B)) := by
      have hs : l₁.Pairwise (@compLe V _ loV D) :=
        @Finset.pairwise_sort (Finset V) (componentFinsets H₁) (@compLe V _ loV D)
          (Classical.decRel _) (@isTrans_compLe V _ loV D) (@stdAntisymm_compLe V _ loV D)
          (@stdTotal_compLe V _ loV D)
      rw [List.pairwise_map]
      refine hs.imp fun {A B} hAB ↦ ?_
      rw [@compLe_def V _ loV D A B, @compRel_def V _ loV D A B] at hAB
      have h : pairLe (subsetTotalDegree D A, (A.card : ℤ))
          (subsetTotalDegree D B, (B.card : ℤ)) := by
        rcases hAB with (htd | ⟨htd, hcard⟩ | ⟨htd, hcard, _⟩) | rfl
        · exact Or.inl htd
        · exact Or.inr ⟨htd, Int.ofNat_le.mpr hcard.le⟩
        · exact Or.inr ⟨htd, Int.ofNat_le.mpr hcard.symm.le⟩
        · exact Or.inr ⟨rfl, le_rfl⟩
      simp only [key, iso_subsetTotalDegree_eq φ, Finset.card_image_of_injective _ φ.injective]
      exact h
    have hp₂ : l₂.Pairwise (fun A B ↦ pairLe (key A) (key B)) := by
      have hs : l₂.Pairwise (@compLe W _ loW E) :=
        @Finset.pairwise_sort (Finset W) (componentFinsets H₂) (@compLe W _ loW E)
          (Classical.decRel _) (@isTrans_compLe W _ loW E) (@stdAntisymm_compLe W _ loW E)
          (@stdTotal_compLe W _ loW E)
      refine hs.imp fun {A B} hAB ↦ ?_
      rw [@compLe_def W _ loW E A B, @compRel_def W _ loW E A B] at hAB
      rcases hAB with (htd | ⟨htd, hcard⟩ | ⟨htd, hcard, _⟩) | rfl
      · exact Or.inl htd
      · exact Or.inr ⟨htd, Int.ofNat_le.mpr hcard.le⟩
      · exact Or.inr ⟨htd, Int.ofNat_le.mpr hcard.symm.le⟩
      · exact Or.inr ⟨rfl, le_rfl⟩
    have hinj_img : Function.Injective (Finset.image (φ : V → W)) :=
      Finset.image_injective φ.injective
    have hperm_fin : (componentFinsets H₂).toList.Perm
        ((componentFinsets H₁).toList.map (Finset.image φ)) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        ((Finset.nodup_toList _).map hinj_img)).mpr fun C ↦ ?_
      simp [hcomp_eq]
    have hperm₁ : (l₁.map (Finset.image φ)).Perm
        ((componentFinsets H₁).toList.map (Finset.image φ)) :=
      (@Finset.sort_perm_toList (Finset V) (componentFinsets H₁) (@compLe V _ loV D)
        (Classical.decRel _) (@isTrans_compLe V _ loV D) (@stdAntisymm_compLe V _ loV D)
        (@stdTotal_compLe V _ loV D)).map (Finset.image φ)
    have hperm₂ : l₂.Perm (componentFinsets H₂).toList :=
      @Finset.sort_perm_toList (Finset W) (componentFinsets H₂) (@compLe W _ loW E)
        (Classical.decRel _) (@isTrans_compLe W _ loW E) (@stdAntisymm_compLe W _ loW E)
        (@stdTotal_compLe W _ loW E)
    have hperm_key : (l₂.map key).Perm ((l₁.map (Finset.image φ)).map key) :=
      ((hperm₂.trans hperm_fin).trans hperm₁.symm).map key
    have hkey_eq : l₂.map key = (l₁.map (Finset.image φ)).map key :=
      hperm_key.eq_of_pairwise (fun _ _ _ _ ↦ hp_antisymm _ _)
        (List.pairwise_map.mpr hp₂) (List.pairwise_map.mpr hp₁)
    have hcard_eq : l₂.map Finset.card = l₁.map Finset.card := by
      have h2 := congrArg (List.map fun p : ℤ × ℤ ↦ p.2.toNat) hkey_eq
      simp only [List.map_map, Function.comp_def, key, Int.toNat_natCast,
        Finset.card_image_of_injective _ φ.injective] at h2
      exact h2
    have hmap_val : (@alphaComp W _ loW E (S.image (Prod.map φ φ))).map PNat.val =
        (@alphaComp V _ loV D S).map PNat.val := by
      rw [@map_val_alphaComp W _ loW E _, @map_val_alphaComp V _ loV D S]
      exact hcard_eq
    exact List.map_injective_iff.mpr PNat.coe_injective hmap_val
  have hinj_prod : Function.Injective (Prod.map (φ : V → W) (φ : V → W)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (φ.injective (Prod.ext_iff.mp h).1)
      (φ.injective (Prod.ext_iff.mp h).2)
  rw [@chromaticNSym_eq_sum_alphaComp W _ R _ loW E,
    @chromaticNSym_eq_sum_alphaComp V _ R _ loV D]
  refine Finset.sum_bij (fun S _ ↦ S.image (Prod.map φ φ))
    (fun S hS ↦ by
      rw [Finset.mem_powerset] at hS ⊢
      intro e he
      obtain ⟨⟨a, b⟩, habS, rfl⟩ := Finset.mem_image.mp he
      rw [mem_arcFinset_iff, Prod.map_apply]
      exact φ.map_rel_iff.mpr (mem_arcFinset_iff.mp (hS habS)))
    (fun S₁ _ S₂ _ h ↦ Finset.image_injective hinj_prod h)
    (fun T hT ↦ by
      rw [Finset.mem_powerset] at hT
      let S : Finset (V × V) := (arcFinset D).filter fun e ↦ Prod.map φ φ e ∈ T
      refine ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_filter, mem_arcFinset_iff, Prod.exists,
        Prod.map_apply, Prod.mk.injEq, S]
      constructor
      · rintro ⟨a, b, ⟨_, habT⟩, rfl, rfl⟩
        exact habT
      · intro hxyT
        obtain ⟨a, rfl⟩ := φ.surjective x
        obtain ⟨b, rfl⟩ := φ.surjective y
        exact ⟨a, b, ⟨φ.map_rel_iff.mp (mem_arcFinset_iff.mp (hT hxyT)), hxyT⟩, rfl, rfl⟩)
    (fun S hS ↦ by
      rw [Finset.card_image_of_injective _ hinj_prod, halpha_iso S hS])

end ChromaticNSymConstruction

end Papers.arxiv_2410_04669
