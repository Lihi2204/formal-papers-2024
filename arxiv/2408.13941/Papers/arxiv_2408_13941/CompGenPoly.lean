module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, "Generalizations of wreath
   product identities via Garsia-Gessel bijections", arXiv:2408.13941 (v1),
   https://arxiv.org/abs/2408.13941. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2408_13941/README.md. -/

public import Papers.arxiv_2408_13941.BlockBijection

/-!
# Composition Generating Polynomials and Order-Invariant Factorization

This module formalizes Lemma 3.15 and Example 3.16 of Tingyao Xiong's paper on wreath product
identities under standard Lean axioms: the length-color generating polynomial `compGenPoly` on
composition-restricted colored sequences, positive-dominant order invariance `compGenPoly_eq_bz`,
and the order-invariant Gaussian $p$-multinomial factorization
`compGenPoly_eq_prod_mul_qMultinomial`.

## Main declarations

* `compGenPoly`, `compGenPoly_def`, `compGenPoly_eq_sum_gamma`.
* `reorderBlockEquiv`, `compGenPoly_eq_bz`, `example_3_16_witness`.
* `compGenPoly_eq_prod_mul_qMultinomial`.

## Source correspondence

- `main.tex` (Section 3, lines 536--583):
  - `\label{4.3}`: `compGenPoly`, `compGenPoly_eq_bz`, `compGenPoly_eq_prod_mul_qMultinomial`.
  - `\label{die tomorrow}`: `example_3_16_witness`.

## Formalization Notes

None. -/

@[expose] public section

namespace Papers.arxiv_2408_13941

/-! ### Composition generating polynomial and order-invariant factorization -/

/-- The length-color generating polynomial
$\sum_{f \in \mathbb{N}_0^{r,n}(\underline{n})} p^{\mathrm{inv}_{\mathcal{O}}(f)}
a^{\mathrm{col}(f)}$
in `MvPolynomial (Fin 2) R` (`p = MvPolynomial.X 0`, `a = MvPolynomial.X 1`). -/
noncomputable def compGenPoly (R : Type*) [CommRing R] {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (ns : CompList n) : MvPolynomial (Fin 2) R :=
  ∑ f : {f : ColoredSeq r n // f ∈ seqOfComp r n ns.1},
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ seqInv O f.1 *
      MvPolynomial.X 1 ^ f.1.colWeight

/-- Explicit unfolding of `compGenPoly`. -/
theorem compGenPoly_def (R : Type*) [CommRing R] {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (ns : CompList n) :
    compGenPoly R O ns =
      ∑ f : {f : ColoredSeq r n // f ∈ seqOfComp r n ns.1},
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ seqInv O f.1 *
          MvPolynomial.X 1 ^ f.1.colWeight := rfl

/-- Rewriting `compGenPoly` as a sum over `GammaBlockSet O ns` via `blockBijection`. -/
theorem compGenPoly_eq_sum_gamma {R : Type*} [CommRing R] {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (ns : CompList n) :
    compGenPoly R O ns =
      ∑ γ : {γ : ColoredPerm r n // γ ∈ GammaBlockSet O ns},
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ len O γ.1 *
          MvPolynomial.X 1 ^ γ.1.colWeight := by
  rw [compGenPoly, ← Equiv.sum_comp (blockBijection O ns)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [blockBijection_apply_val, seqInv_def, colWeight_toColoredPerm]

/-- Equivalence between `GammaBlockSet P ns` and `GammaBlockSet O ns` induced by
`reorderPosColors P O` for any two positive-dominant orderings `P` and `O`. -/
def reorderBlockEquiv {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (ns : CompList n) :
    {γ : ColoredPerm r n // γ ∈ GammaBlockSet P ns} ≃
      {δ : ColoredPerm r n // δ ∈ GammaBlockSet O ns} where
  toFun γ :=
    ⟨reorderPosColors P O γ.1,
      ⟨fun k hk ↦ (colorVec_eq_zero_reorderPosColors_iff P O γ.1 k).mpr (γ.2.1 k hk),
       fun a _b hblk hab ↦ strictMonoOn_entry_reorderPosColors hP hO γ.1
         (S := {k : Fin n | blockIndex ns k = blockIndex ns a})
         (fun i hi j hj hij ↦ γ.2.2 i j (hi.trans hj.symm) hij) rfl hblk.symm hab⟩⟩
  invFun δ :=
    ⟨reorderPosColors O P δ.1,
      ⟨fun k hk ↦ (colorVec_eq_zero_reorderPosColors_iff O P δ.1 k).mpr (δ.2.1 k hk),
       fun a _b hblk hab ↦ strictMonoOn_entry_reorderPosColors hO hP δ.1
         (S := {k : Fin n | blockIndex ns k = blockIndex ns a})
         (fun i hi j hj hij ↦ δ.2.2 i j (hi.trans hj.symm) hij) rfl hblk.symm hab⟩⟩
  left_inv γ := Subtype.ext (reorderPosColors_symm P O γ.1)
  right_inv δ := Subtype.ext (reorderPosColors_symm O P δ.1)

/-- Order invariance of `compGenPoly`:
`compGenPoly R O ns = compGenPoly R (bzLinearOrder r n) ns`. -/
theorem compGenPoly_eq_bz (R : Type*) [CommRing R] {r n : ℕ} [NeZero r]
    {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O) (ns : CompList n) :
    compGenPoly R O ns = compGenPoly R (bzLinearOrder r n) ns := by
  rw [compGenPoly_eq_sum_gamma, compGenPoly_eq_sum_gamma,
    ← Equiv.sum_comp (reorderBlockEquiv (isPositiveDominant_bzLinearOrder r n) hO ns)]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  dsimp [reorderBlockEquiv]
  rw [len_reorderPosColors (isPositiveDominant_bzLinearOrder r n) hO γ.1,
    colWeight_reorderPosColors]

/-- Concrete verification of positive-colored subset reordering and statistics invariance for
$r = 3$, $n = 6$, $\underline{n} = (2, 2, 2)$ between A-R ordering $\mathcal{Q}$ and B-Z ordering
$\mathcal{P}$: $\delta = (3, 6, 1^2, 4^1, 5^1, 2)$ and $\gamma = (3, 6, 5^1, 4^1, 1^2, 2)$ both
have $\mathrm{inv} = 8$, $\mathrm{col} = 4$, and $\mathrm{len} = 19$. -/
theorem example_3_16_witness :
    let ns : CompList 6 := ⟨[2, 2, 2], rfl⟩
    let δ : ColoredPerm 3 6 :=
      ⟨mkPermFin ![2, 5, 0, 3, 4, 1] ![2, 5, 0, 3, 4, 1] (by decide) (by decide),
        ![0, 0, 2, 1, 1, 0]⟩
    let γ : ColoredPerm 3 6 :=
      ⟨mkPermFin ![2, 5, 4, 3, 0, 1] ![4, 5, 0, 3, 2, 1] (by decide) (by decide),
        ![0, 0, 1, 1, 2, 0]⟩
    let f : ColoredSeq 3 6 := ![⟨1, 2, by decide⟩, ⟨2, 0, by decide⟩, ColoredNat.zero,
      ⟨1, 1, by decide⟩, ⟨2, 1, by decide⟩, ColoredNat.zero]
    let g : ColoredSeq 3 6 := ![⟨2, 2, by decide⟩, ⟨2, 0, by decide⟩, ColoredNat.zero,
      ⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩, ColoredNat.zero]
    have hδ : δ ∈ GammaBlockSet (arLinearOrder 3 6) ns := by decide
    have hγ : γ ∈ GammaBlockSet (bzLinearOrder 3 6) ns := by decide
    reorderBlockEquiv (isPositiveDominant_arLinearOrder 3 6)
      (isPositiveDominant_bzLinearOrder 3 6) ns ⟨δ, hδ⟩ = ⟨γ, hγ⟩ ∧
      toColoredPerm (arLinearOrder 3 6) f = δ ∧ toColoredPerm (bzLinearOrder 3 6) g = γ ∧
      inv (arLinearOrder 3 6) δ = 8 ∧ inv (bzLinearOrder 3 6) γ = 8 ∧
      δ.colWeight = 4 ∧ γ.colWeight = 4 ∧
      seqInv (arLinearOrder 3 6) f = 19 ∧ seqInv (bzLinearOrder 3 6) g = 19 := by
  intro ns δ γ f g hδ hγ
  have hf_eq : toColoredPerm (arLinearOrder 3 6) f = δ := by
    rw [toColoredPerm_eq_iff]
    refine ⟨fun k ↦ by fin_cases k <;> decide,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide,
      fun a b hab hval ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | exact absurd hval (by decide) | decide⟩
  have hg_eq : toColoredPerm (bzLinearOrder 3 6) g = γ := by
    rw [toColoredPerm_eq_iff]
    refine ⟨fun k ↦ by fin_cases k <;> decide,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide,
      fun a b hab hval ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | exact absurd hval (by decide) | decide⟩
  have hreord_perm : reorderPosColors (arLinearOrder 3 6) (bzLinearOrder 3 6) δ = γ := by
    refine ColoredPerm.ext_entry fun i ↦ ?_
    have hpos_case (idx : Fin 6) (h0 : δ.entry idx ∈ posColorEntries δ)
        (h1 : γ.entry idx ∈ posColorEntries δ)
        (hrk : orderRank (arLinearOrder 3 6) (posColorEntries δ) (δ.entry idx) =
          orderRank (bzLinearOrder 3 6) (posColorEntries δ) (γ.entry idx)) :
        (reorderSubset (arLinearOrder 3 6) (bzLinearOrder 3 6) δ (posColorEntries δ)
          (posColorEntries_subset_image_entry δ)).entry idx = γ.entry idx := by
      refine (entry_reorderSubset_of_mem _ _ δ _
        (posColorEntries_subset_image_entry δ) h0).trans ?_
      rw [← orderRank_eq_iff (bzLinearOrder 3 6) (rankTransferEquiv _ _ _ _).2 h1,
        orderRank_rankTransferEquiv]
      exact hrk
    fin_cases i
    · exact entry_reorderSubset_of_notMem _ _ δ _ (posColorEntries_subset_image_entry δ) (by decide)
    · exact entry_reorderSubset_of_notMem _ _ δ _ (posColorEntries_subset_image_entry δ) (by decide)
    · exact hpos_case ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    · exact hpos_case ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    · exact hpos_case ⟨4, by decide⟩ (by decide) (by decide) (by decide)
    · exact entry_reorderSubset_of_notMem _ _ δ _ (posColorEntries_subset_image_entry δ) (by decide)
  refine ⟨Subtype.ext hreord_perm, hf_eq, hg_eq, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [seqInv_def, hf_eq]; decide
  · rw [seqInv_def, hg_eq]; decide

section BZCompGenPoly

private def CompList.decAt {n : ℕ} (ns : CompList (n + 1)) (t : Fin ns.1.length)
    (ht : 0 < ns.1[t]) : CompList n :=
  ⟨ns.1.set t.val (ns.1[t.val] - 1), by
    have hs := sum_list_set_sub_one ns.1 t.val t.isLt ht
    omega⟩

private def skipAt {m : ℕ} (pos : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < pos.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private def unskipAt {m : ℕ} (pos : Fin (m + 1)) (k : Fin (m + 1)) (hk : k ≠ pos) : Fin m :=
  if hlt : k.val < pos.val then ⟨k.val, by have := pos.isLt; omega⟩
  else ⟨k.val - 1, by
    have hne : k.val ≠ pos.val := fun h ↦ hk (Fin.ext h)
    have := k.isLt
    omega⟩

private lemma skipAt_ne {m : ℕ} (pos : Fin (m + 1)) (i : Fin m) : skipAt pos i ≠ pos := by
  intro h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := pos.isLt
  simp only [skipAt] at hv
  split_ifs at hv <;> simp only [] at hv <;> omega

private lemma skipAt_lt_iff {m : ℕ} (pos : Fin (m + 1)) (i j : Fin m) :
    skipAt pos i < skipAt pos j ↔ i < j := by
  simp only [skipAt, Fin.lt_def]
  split_ifs <;> dsimp <;> omega

private lemma skipAt_injective {m : ℕ} (pos : Fin (m + 1)) : Function.Injective (skipAt pos) := by
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd ((skipAt_lt_iff pos i j).mpr hij) (by rw [h]; exact lt_irrefl _)
  · rfl
  · exact absurd ((skipAt_lt_iff pos j i).mpr hji) (by rw [h]; exact lt_irrefl _)

private lemma unskipAt_skipAt {m : ℕ} (pos : Fin (m + 1)) (i : Fin m) :
    unskipAt pos (skipAt pos i) (skipAt_ne pos i) = i := by
  ext
  by_cases hlt : i.val < pos.val
  · simp [unskipAt, skipAt, hlt]
  · simp only [unskipAt, skipAt, hlt, ↓reduceIte]
    have hnot : ¬ i.val + 1 < pos.val := by omega
    simp [hnot]

private lemma skipAt_unskipAt {m : ℕ} (pos : Fin (m + 1)) {k : Fin (m + 1)} (hk : k ≠ pos) :
    skipAt pos (unskipAt pos k hk) = k := by
  have hv : k.val ≠ pos.val := fun h ↦ hk (Fin.ext h)
  ext
  dsimp only [skipAt, unskipAt]
  by_cases hlt : k.val < pos.val
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte]
    have hnot : ¬ k.val - 1 < pos.val := by omega
    simp only [hnot, ↓reduceIte]
    omega

private lemma exists_skipAt_eq {m : ℕ} (pos : Fin (m + 1)) {k : Fin (m + 1)} (hk : k ≠ pos) :
    ∃ i : Fin m, skipAt pos i = k := ⟨unskipAt pos k hk, skipAt_unskipAt pos hk⟩

private def deleteLastBase {r m : ℕ} (γ : ColoredPerm r (m + 1)) : ColoredPerm r m :=
  let pos := γ.perm.symm (Fin.last m)
  have hlt_m : ∀ i : Fin m, (γ.perm (skipAt pos i)).val < m := fun i ↦ by
    have hne : γ.perm (skipAt pos i) ≠ Fin.last m := fun h ↦
      skipAt_ne pos i (γ.perm.injective (h.trans (Equiv.apply_symm_apply _ _).symm))
    have hlt := (γ.perm (skipAt pos i)).isLt
    have hval_ne : (γ.perm (skipAt pos i)).val ≠ m := fun h ↦ hne (Fin.ext h)
    omega
  ⟨mkPermFin (fun i : Fin m ↦ ⟨(γ.perm (skipAt pos i)).val, hlt_m i⟩)
      (fun v : Fin m ↦ unskipAt pos (γ.perm.symm v.castSucc) fun h ↦
        Fin.castSucc_ne_last v (by simpa [pos] using congrArg γ.perm h))
      (fun i : Fin m ↦ by
        have hcast : (⟨(γ.perm (skipAt pos i)).val, hlt_m i⟩ : Fin m).castSucc =
            γ.perm (skipAt pos i) := Fin.ext rfl
        simp only [hcast, Equiv.symm_apply_apply, unskipAt_skipAt])
      (fun v : Fin m ↦ by
        have hne : γ.perm.symm v.castSucc ≠ pos := fun h ↦
          Fin.castSucc_ne_last v (by simpa [pos] using congrArg γ.perm h)
        ext
        simp [skipAt_unskipAt pos hne]),
    fun i : Fin m ↦ γ.colorVec (skipAt pos i)⟩

private theorem deleteLastBase_entry_castSucc {r m : ℕ} (γ : ColoredPerm r (m + 1)) (i : Fin m) :
    ((deleteLastBase γ).entry i).castSucc = γ.entry (skipAt (γ.perm.symm (Fin.last m)) i) := by
  ext <;> rfl

private def insertLastBase {r m : ℕ} (pos : Fin (m + 1)) (c : Fin r) (γ' : ColoredPerm r m) :
    ColoredPerm r (m + 1) :=
  ⟨mkPermFin (fun k : Fin (m + 1) ↦
        if hk : k = pos then Fin.last m else (γ'.perm (unskipAt pos k hk)).castSucc)
      (fun v : Fin (m + 1) ↦ if hv : v = Fin.last m then pos
        else skipAt pos (γ'.perm.symm ⟨v.val, by
          have := v.isLt; have : v.val ≠ m := fun h ↦ hv (Fin.ext h); omega⟩))
      (fun k : Fin (m + 1) ↦ by
        by_cases hk : k = pos
        · simp [hk]
        · simp [hk, Fin.castSucc_ne_last _, skipAt_unskipAt pos hk])
      (fun v : Fin (m + 1) ↦ by
        by_cases hv : v = Fin.last m
        · simp [hv]
        · simp [hv, skipAt_ne pos, unskipAt_skipAt]),
    fun k : Fin (m + 1) ↦ if hk : k = pos then c else γ'.colorVec (unskipAt pos k hk)⟩

private theorem insertLastBase_perm_pos {r m : ℕ} (pos : Fin (m + 1)) (c : Fin r)
    (γ' : ColoredPerm r m) : (insertLastBase pos c γ').perm pos = Fin.last m := by
  simp [insertLastBase, mkPermFin_apply]

private theorem insertLastBase_entry_pos {r m : ℕ} (pos : Fin (m + 1)) (c : Fin r)
    (γ' : ColoredPerm r m) :
    (insertLastBase pos c γ').entry pos = ColoredEntry.posEntry (Fin.last m) c := by
  ext <;> simp [insertLastBase, mkPermFin_apply]

private theorem insertLastBase_entry_skipAt {r m : ℕ} (pos : Fin (m + 1)) (c : Fin r)
    (γ' : ColoredPerm r m) (i : Fin m) :
    (insertLastBase pos c γ').entry (skipAt pos i) = (γ'.entry i).castSucc := by
  ext <;> simp [insertLastBase, mkPermFin_apply, skipAt_ne pos i, unskipAt_skipAt]

private theorem deleteLastBase_insertLastBase {r m : ℕ} (pos : Fin (m + 1)) (c : Fin r)
    (γ' : ColoredPerm r m) : deleteLastBase (insertLastBase pos c γ') = γ' := by
  have hpos : (insertLastBase pos c γ').perm.symm (Fin.last m) = pos :=
    (insertLastBase pos c γ').perm.injective (by simp [insertLastBase_perm_pos])
  ext i
  · have hskip : skipAt ((insertLastBase pos c γ').perm.symm (Fin.last m)) i = skipAt pos i :=
      congrArg (fun p ↦ skipAt p i) hpos
    change ((insertLastBase pos c γ').perm
      (skipAt ((insertLastBase pos c γ').perm.symm (Fin.last m)) i)).val = (γ'.perm i).val
    rw [hskip]
    simp [insertLastBase, mkPermFin_apply, skipAt_ne pos i, unskipAt_skipAt]
  · have hskip : skipAt ((insertLastBase pos c γ').perm.symm (Fin.last m)) i = skipAt pos i :=
      congrArg (fun p ↦ skipAt p i) hpos
    change ((insertLastBase pos c γ').colorVec
      (skipAt ((insertLastBase pos c γ').perm.symm (Fin.last m)) i)).val = (γ'.colorVec i).val
    rw [hskip]
    simp [insertLastBase, skipAt_ne pos i, unskipAt_skipAt]

private theorem insertLastBase_deleteLastBase {r m : ℕ} (γ : ColoredPerm r (m + 1)) :
    let pos := γ.perm.symm (Fin.last m)
    insertLastBase pos (γ.colorVec pos) (deleteLastBase γ) = γ := by
  intro pos
  refine ColoredPerm.ext_entry fun k ↦ ?_
  by_cases hk : k = pos
  · subst hk
    rw [insertLastBase_entry_pos]
    ext <;> simp [pos]
  · obtain ⟨i, rfl⟩ := exists_skipAt_eq pos hk
    rw [insertLastBase_entry_skipAt, deleteLastBase_entry_castSucc]

private theorem colWeight_insertLastBase {r m : ℕ} (pos : Fin (m + 1)) (c : Fin r)
    (γ' : ColoredPerm r m) : (insertLastBase pos c γ').colWeight = c.val + γ'.colWeight := by
  rw [ColoredPerm.colWeight_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pos)]
  congr 1
  · simp [insertLastBase]
  · symm
    refine Finset.sum_bij (fun (i : Fin m) _ ↦ skipAt pos i)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨skipAt_ne pos i, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ skipAt_injective pos h)
      (fun k hk ↦
        ⟨unskipAt pos k (Finset.mem_erase.mp hk).1, Finset.mem_univ _,
          skipAt_unskipAt pos (Finset.mem_erase.mp hk).1⟩)
      (fun i _ ↦ by simp [insertLastBase, skipAt_ne pos i, unskipAt_skipAt])

private lemma card_inv_avoiding_pos {r m : ℕ} (pos : Fin (m + 1)) (c : Fin r)
    (γ' : ColoredPerm r m) :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
      p.1 ≠ pos ∧ p.2 ≠ pos ∧ p.1 < p.2 ∧
        (bzLinearOrder r (m + 1)).lt ((insertLastBase pos c γ').entry p.2)
          ((insertLastBase pos c γ').entry p.1)).card = inv (bzLinearOrder r m) γ' := by
  rw [inv_def]
  refine Finset.card_bij
    (fun p hp ↦ (unskipAt pos p.1 (Finset.mem_filter.mp hp).2.1,
      unskipAt pos p.2 (Finset.mem_filter.mp hp).2.2.1))
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, ha, hb, hlt, hord⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(skipAt_lt_iff pos _ _).mp (by rwa [skipAt_unskipAt pos ha, skipAt_unskipAt pos hb]),
        (bzLinearOrder_lt_castSucc_iff _ _).mp (by
          rw [← insertLastBase_entry_skipAt pos c γ', ← insertLastBase_entry_skipAt pos c γ',
            skipAt_unskipAt pos ha, skipAt_unskipAt pos hb]
          exact hord)⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rcases Finset.mem_filter.mp hp₁ with ⟨_, ha₁, hb₁, _⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, ha₂, hb₂, _⟩
      have h1 := congrArg (skipAt pos ∘ Prod.fst) heq
      have h2 := congrArg (skipAt pos ∘ Prod.snd) heq
      dsimp at h1 h2
      rw [skipAt_unskipAt pos ha₁, skipAt_unskipAt pos ha₂] at h1
      rw [skipAt_unskipAt pos hb₁, skipAt_unskipAt pos hb₂] at h2
      exact Prod.ext h1 h2)
    (fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨_, hlt, hord⟩
      refine ⟨(skipAt pos q.1, skipAt pos q.2), ?_,
        Prod.ext (unskipAt_skipAt pos q.1) (unskipAt_skipAt pos q.2)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, skipAt_ne pos,
        not_false_eq_true, skipAt_lt_iff pos, insertLastBase_entry_skipAt,
        bzLinearOrder_lt_castSucc_iff]
      exact ⟨hlt, hord⟩)

private theorem len_insertLastBase {r m : ℕ} [NeZero r] (pos : Fin (m + 1)) (c : Fin r)
    (γ' : ColoredPerm r m) :
    len (bzLinearOrder r (m + 1)) (insertLastBase pos c γ') =
      (if c.val = 0 then m - pos.val else (c.val + m) + pos.val) +
        len (bzLinearOrder r m) γ' := by
  let γ := insertLastBase pos c γ'
  have hsum_tail :
      (∑ i ∈ (Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < (γ.colorVec i).val)).erase pos,
        ((γ.perm i).val + (γ.colorVec i).val)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < (γ'.colorVec i).val),
        ((γ'.perm i).val + (γ'.colorVec i).val) := by
    symm
    refine Finset.sum_bij (fun (i : Fin m) _ ↦ skipAt pos i)
      (fun i hi ↦ by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          skipAt_ne pos i, not_false_eq_true] at hi ⊢
        simpa [γ, insertLastBase, skipAt_ne pos i, unskipAt_skipAt] using hi)
      (fun _ _ _ _ h ↦ skipAt_injective pos h)
      (fun k hk ↦ by
        have hk' := Finset.mem_erase.mp hk
        obtain ⟨i, rfl⟩ := exists_skipAt_eq pos hk'.1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [γ, insertLastBase, skipAt_ne pos i, unskipAt_skipAt] using
            (Finset.mem_filter.mp hk'.2).2⟩, rfl⟩)
      (fun i _ ↦ by simp [γ, insertLastBase, mkPermFin_apply, skipAt_ne pos i, unskipAt_skipAt])
  rcases Nat.eq_zero_or_pos c.val with hc0 | hc_pos
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc0 h), len_def, len_def]
    have hpos_of : γ.entry pos = ColoredEntry.ofFin (Fin.last (m + 1)) := by
      rw [insertLastBase_entry_pos]
      ext <;> simp [hc0]
    have hc0_fin : c = 0 := Fin.ext hc0
    have hnot : pos ∉ Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < (γ.colorVec i).val) := by
      simp [γ, insertLastBase, hc0_fin]
    have hsum_eq :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < (γ.colorVec i).val),
          ((γ.perm i).val + (γ.colorVec i).val)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < (γ'.colorVec i).val),
          ((γ'.perm i).val + (γ'.colorVec i).val) := by
      rw [← Finset.erase_eq_of_notMem hnot]
      exact hsum_tail
    have hinv_eq :
        inv (bzLinearOrder r (m + 1)) γ = (m - pos.val) + inv (bzLinearOrder r m) γ' := by
      rw [inv_def, ← Finset.card_filter_add_card_filter_not (fun p : Fin (m + 1) × Fin (m + 1) ↦
        p.1 = pos)]
      simp only [Finset.filter_filter]
      have hS₁ :
          (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
            (p.1 < p.2 ∧ (bzLinearOrder r (m + 1)).lt (γ.entry p.2) (γ.entry p.1)) ∧ p.1 = pos) =
          (Finset.Ioi pos).image (fun k : Fin (m + 1) ↦ (pos, k)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Ioi]
        refine ⟨fun ⟨⟨hab, _⟩, rfl⟩ ↦ ⟨b, hab, rfl⟩, ?_⟩
        rintro ⟨k, hk, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
        refine ⟨⟨hk, ?_⟩, rfl⟩
        rw [hpos_of]
        exact bzLinearOrder_lt_ofFin_last fun heq ↦
          ne_of_gt hk (γ.entry_injective (heq.trans hpos_of.symm))
      have hS₂ :
          (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
            (p.1 < p.2 ∧
              (bzLinearOrder r (m + 1)).lt (γ.entry p.2) (γ.entry p.1)) ∧ ¬ p.1 = pos).card
          = inv (bzLinearOrder r m) γ' := by
        rw [← card_inv_avoiding_pos pos c γ']
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨hlt, hord⟩, ha⟩ ↦ ⟨ha, fun hb ↦ ?_, hlt, hord⟩,
          fun ⟨ha, _, hlt, hord⟩ ↦ ⟨⟨hlt, hord⟩, ha⟩⟩
        rw [hb, hpos_of] at hord
        exact absurd hord (@lt_asymm _ (bzLinearOrder r (m + 1)).toPreorder _ _
          (bzLinearOrder_lt_ofFin_last fun heq ↦ ha (γ.entry_injective (heq.trans hpos_of.symm))))
      rw [hS₁, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Fin.card_Ioi,
        hS₂]
      have : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      omega
    rw [hinv_eq, hsum_eq, add_assoc]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc_pos.ne'), len_def, len_def]
    have hpos_ent := insertLastBase_entry_pos pos c γ'
    have hc_fin : (0 : Fin r) < c := hc_pos
    have hpos_mem : pos ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < (γ.colorVec i).val) := by
      simp [γ, insertLastBase, hc_fin]
    have hsum_eq :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < (γ.colorVec i).val),
          ((γ.perm i).val + (γ.colorVec i).val)) =
        (m + c.val) + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < (γ'.colorVec i).val),
          ((γ'.perm i).val + (γ'.colorVec i).val) := by
      rw [← Finset.add_sum_erase _ _ hpos_mem, hsum_tail]
      simp [γ, insertLastBase, mkPermFin_apply]
    have hinv_eq : inv (bzLinearOrder r (m + 1)) γ = pos.val + inv (bzLinearOrder r m) γ' := by
      rw [inv_def, ← Finset.card_filter_add_card_filter_not (fun p : Fin (m + 1) × Fin (m + 1) ↦
        p.2 = pos)]
      simp only [Finset.filter_filter]
      have hS₁ :
          (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
            (p.1 < p.2 ∧ (bzLinearOrder r (m + 1)).lt (γ.entry p.2) (γ.entry p.1)) ∧ p.2 = pos) =
          (Finset.Iio pos).image (fun k : Fin (m + 1) ↦ (k, pos)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
        refine ⟨fun ⟨⟨hab, _⟩, rfl⟩ ↦ ⟨a, hab, rfl⟩, ?_⟩
        rintro ⟨k, hk, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
        refine ⟨⟨hk, ?_⟩, rfl⟩
        rw [hpos_ent]
        obtain ⟨i, rfl⟩ := exists_skipAt_eq pos (ne_of_lt hk)
        rw [insertLastBase_entry_skipAt]
        exact bzLinearOrder_posEntry_last_lt hc_pos (by simp)
      have hS₂ :
          (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
            (p.1 < p.2 ∧
              (bzLinearOrder r (m + 1)).lt (γ.entry p.2) (γ.entry p.1)) ∧ ¬ p.2 = pos).card
          = inv (bzLinearOrder r m) γ' := by
        rw [← card_inv_avoiding_pos pos c γ']
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨hlt, hord⟩, hb⟩ ↦ ⟨fun ha ↦ ?_, hb, hlt, hord⟩,
          fun ⟨_, hb, hlt, hord⟩ ↦ ⟨⟨hlt, hord⟩, hb⟩⟩
        rw [ha, hpos_ent] at hord
        obtain ⟨j, hj⟩ := exists_skipAt_eq pos hb
        rw [← hj, insertLastBase_entry_skipAt] at hord
        exact absurd hord (@lt_asymm _ (bzLinearOrder r (m + 1)).toPreorder _ _
          (bzLinearOrder_posEntry_last_lt hc_pos (by simp)))
      rw [hS₁, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1), Fin.card_Iio,
        hS₂]
    rw [hinv_eq, hsum_eq]
    omega

private lemma sum_take_set_sub_one :
    ∀ (ns : List ℕ) (t j : ℕ) (ht : t < ns.length), 0 < ns[t]'ht →
      ((ns.set t ((ns[t]'ht) - 1)).take j).sum + (if t < j then 1 else 0) = (ns.take j).sum
  | [], _, _, ht, _ => absurd ht (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => by simp
  | _ :: _, 0, j + 1, _, hpos => by
    simp only [List.set_cons_zero, List.take_succ_cons, List.sum_cons, List.getElem_cons_zero,
      Nat.zero_lt_succ, ↓reduceIte] at hpos ⊢
    omega
  | _ :: ms, t + 1, j + 1, ht, hpos => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ,
      Nat.succ_lt_succ_iff] at hpos ⊢
    have ih := sum_take_set_sub_one ms t j (Nat.lt_of_succ_lt_succ ht) hpos
    omega

private lemma blockIndex_unskipAt_eq {m : ℕ} (ns : CompList (m + 1)) (t : Fin ns.1.length)
    (ht : 0 < ns.1[t]) (pos : Fin (m + 1)) (hpos_blk : blockIndex ns pos = t)
    (k : Fin (m + 1)) (hk : k ≠ pos) :
    (blockIndex (ns.decAt t ht) (unskipAt pos k hk)).val = (blockIndex ns k).val := by
  let j := blockIndex ns k
  have hlen : (ns.decAt t ht).1.length = ns.1.length := List.length_set
  suffices h : blockIndex (ns.decAt t ht) (unskipAt pos k hk) = ⟨j.val, hlen.symm ▸ j.isLt⟩ from
    congrArg Fin.val h
  have hkj_lo : blockOffsets ns.1 j ≤ k.val := (blockOffsets_le_and_lt ns k).1
  have hkj_hi : k.val < blockOffsets ns.1 j + ns.1[j] := (blockOffsets_le_and_lt ns k).2
  have hpos_lo := (blockOffsets_le_and_lt ns pos).1
  have hpos_hi := (blockOffsets_le_and_lt ns pos).2
  simp only [hpos_blk, Fin.getElem_fin] at hpos_lo hpos_hi hkj_lo hkj_hi ht
  rw [blockOffsets_def] at hpos_lo hpos_hi hkj_lo hkj_hi
  have htk0 := sum_take_set_sub_one ns.1 t.val j.val t.isLt ht
  have htk1 := sum_take_set_sub_one ns.1 t.val (j.val + 1) t.isLt ht
  have hv : k.val ≠ pos.val := fun h ↦ hk (Fin.ext h)
  refine blockIndex_eq_of_mem (ns.decAt t ht) (unskipAt pos k hk) ⟨j.val, hlen.symm ▸ j.isLt⟩ ?_ ?_
  · change ((ns.1.set t.val (ns.1[t.val] - 1)).take j.val).sum ≤ (unskipAt pos k hk).val
    by_cases hjt : j.val ≤ t.val
    · have hp_lo : (ns.1.take j.val).sum ≤ pos.val := by
        rcases eq_or_lt_of_le hjt with heq | hlt
        · rw [heq]; exact hpos_lo
        · have h1 := blockOffsets_add_le_of_lt ns.1 hlt
          rw [blockOffsets_def, blockOffsets_def, Fin.getElem_fin] at h1
          omega
      dsimp only [unskipAt]
      split_ifs at htk0 ⊢ <;> simp only [] <;> omega
    · have ht_lt : t.val < j.val := Nat.lt_of_not_ge hjt
      have h1' := blockOffsets_add_le_of_lt ns.1 ht_lt
      rw [blockOffsets_def, blockOffsets_def, Fin.getElem_fin] at h1'
      dsimp only [unskipAt]
      split_ifs at htk0 ⊢ <;> simp only [] <;> omega
  · rw [blockOffsets_add_getElem]
    change (unskipAt pos k hk).val < ((ns.1.set t.val (ns.1[t.val] - 1)).take (j.val + 1)).sum
    have htake_j1 : (ns.1.take (j.val + 1)).sum = (ns.1.take j.val).sum + ns.1[j.val] := by
      rw [← blockOffsets_add_getElem, blockOffsets_def, Fin.getElem_fin]
    rw [htake_j1] at htk1
    by_cases hjt : j.val < t.val
    · have hnot_t : ¬ t.val < j.val + 1 := by omega
      simp only [hnot_t, ↓reduceIte] at htk1
      simp only [unskipAt]
      split_ifs <;> simp only [] <;> omega
    · have ht_lt_j1 : t.val < j.val + 1 := by omega
      simp only [ht_lt_j1, ↓reduceIte] at htk1
      rcases eq_or_lt_of_le (Nat.not_lt.mp hjt) with heq | hlt
      · have heq_get : ns.1[t.val] = ns.1[j.val] := by congr 1
        have heq_take : (ns.1.take t.val).sum = (ns.1.take j.val).sum := by rw [heq]
        simp only [unskipAt]
        split_ifs <;> simp only [] <;> omega
      · have h1 := blockOffsets_add_le_of_lt ns.1 hlt
        rw [blockOffsets_def, blockOffsets_def, Fin.getElem_fin] at h1
        simp only [unskipAt]
        split_ifs <;> simp only [] <;> omega

private lemma sigma_pair_subtype_eq {α β γ : Type*} {P : α → β → Prop} {Q : α → γ → Prop}
    {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : {_v : β // P a₁ _v}} {b₂ : {_v : β // P a₂ _v}} (hb : b₁.1 = b₂.1)
    {c₁ : {_w : γ // Q a₁ _w}} {c₂ : {_w : γ // Q a₂ _w}} (hc : c₁.1 = c₂.1) :
    (⟨a₁, (b₁, c₁)⟩ : Σ a, {_v : β // P a _v} × {_w : γ // Q a _w}) = ⟨a₂, (b₂, c₂)⟩ := by
  subst ha; cases Subtype.ext hb; cases Subtype.ext hc; rfl

private def bzLastBaseEquiv {r m : ℕ} [NeZero r] (ns : CompList (m + 1)) :
    {γ : ColoredPerm r (m + 1) // γ ∈ GammaBlockSet (bzLinearOrder r (m + 1)) ns} ≃
      Σ t : {t : Fin ns.1.length // 0 < ns.1[t]}, {c : Fin r // t.1.val = 0 → c.val = 0} ×
          {γ' : ColoredPerm r m // γ' ∈ GammaBlockSet (bzLinearOrder r m) (ns.decAt t.1 t.2)} where
  toFun γ :=
    let pos := γ.1.perm.symm (Fin.last m)
    let t := blockIndex ns pos
    have ht : 0 < ns.1[t] := by
      have hb := blockOffsets_le_and_lt ns pos
      change blockOffsets ns.1 t ≤ pos.val ∧ pos.val < blockOffsets ns.1 t + ns.1[t] at hb
      omega
    ⟨⟨t, ht⟩, ⟨⟨γ.1.colorVec pos, fun ht0 ↦ γ.2.1 pos ht0⟩, ⟨deleteLastBase γ.1, ⟨fun i hi0 ↦ by
        dsimp [deleteLastBase]
        have hblk := blockIndex_unskipAt_eq ns t ht pos rfl (skipAt pos i) (skipAt_ne pos i)
        rw [unskipAt_skipAt] at hblk
        exact γ.2.1 (skipAt pos i) (hblk ▸ hi0),
       fun a b hblk hab ↦ by
        rw [← bzLinearOrder_lt_castSucc_iff, deleteLastBase_entry_castSucc,
          deleteLastBase_entry_castSucc]
        refine γ.2.2 (skipAt pos a) (skipAt pos b) ?_ ((skipAt_lt_iff pos a b).mpr hab)
        have ha := blockIndex_unskipAt_eq ns t ht pos rfl (skipAt pos a) (skipAt_ne pos a)
        have hb := blockIndex_unskipAt_eq ns t ht pos rfl (skipAt pos b) (skipAt_ne pos b)
        rw [unskipAt_skipAt] at ha hb
        exact Fin.ext (ha.symm.trans ((congrArg Fin.val hblk).trans hb))⟩⟩⟩⟩
  invFun s :=
    let t := s.1.1
    let ht : 0 < ns.1[t] := s.1.2
    let c := s.2.1.1
    let posVal := if c.val = 0 then blockOffsets ns.1 t + (ns.1[t] - 1) else blockOffsets ns.1 t
    have hpos_lt : posVal < m + 1 := by
      have hsum := sum_take_mono ns.1 (Nat.succ_le_of_lt t.isLt)
      rw [List.take_length, ← blockOffsets_add_getElem, ns.2] at hsum
      simp only [posVal]
      split_ifs <;> omega
    let pos : Fin (m + 1) := ⟨posVal, hpos_lt⟩
    have hpos_blk : blockIndex ns pos = t :=
      blockIndex_eq_of_mem ns pos t (by simp only [pos, posVal]; split_ifs <;> omega)
        (by simp only [pos, posVal]; split_ifs <;> omega)
    ⟨insertLastBase pos c s.2.2.1,
      ⟨fun k hk0 ↦ by
        by_cases hk : k = pos
        · subst hk
          simp only [insertLastBase]
          exact s.2.1.2 ((congrArg Fin.val hpos_blk).symm.trans hk0)
        · obtain ⟨i, rfl⟩ := exists_skipAt_eq pos hk
          have hblk := blockIndex_unskipAt_eq ns t ht pos hpos_blk (skipAt pos i) (skipAt_ne pos i)
          rw [unskipAt_skipAt] at hblk
          simpa [insertLastBase, skipAt_ne pos i, unskipAt_skipAt] using
            s.2.2.2.1 i (hblk.trans hk0),
       fun a b hblk hab ↦ by
        by_cases ha : a = pos
        · subst ha
          obtain ⟨j, rfl⟩ := exists_skipAt_eq pos (ne_of_gt hab)
          have hpos_lt_j : pos.val < (skipAt pos j).val := Fin.lt_def.mp hab
          have hcj : 0 < c.val := by
            by_contra hc_zero
            have hc0' : c.val = 0 := by omega
            have hpos_val : pos.val = blockOffsets ns.1 t + (ns.1[t] - 1) := by
              dsimp [pos, posVal]; simp [hc0']
            have hb_hi := (blockOffsets_le_and_lt ns (skipAt pos j)).2
            simp only [← hblk, hpos_blk] at hb_hi
            omega
          rw [insertLastBase_entry_pos, insertLastBase_entry_skipAt]
          refine bzLinearOrder_posEntry_last_lt hcj ?_
          simp only [ColoredEntry.castSucc_val, Fin.val_castSucc, ColoredPerm.entry_val_val]
          exact Nat.succ_lt_succ (s.2.2.1.perm j).isLt
        · by_cases hb : b = pos
          · subst hb
            obtain ⟨i, rfl⟩ := exists_skipAt_eq pos ha
            have hi_lt_pos : (skipAt pos i).val < pos.val := Fin.lt_def.mp hab
            have hc0' : c.val = 0 := by
              by_contra hc_pos
              have hpos_val : pos.val = blockOffsets ns.1 t := by dsimp [pos, posVal]; simp [hc_pos]
              have hi_lo := (blockOffsets_le_and_lt ns (skipAt pos i)).1
              simp only [hblk, hpos_blk] at hi_lo
              omega
            rw [insertLastBase_entry_pos, insertLastBase_entry_skipAt]
            have hof : (ColoredEntry.posEntry (Fin.last m) c : ColoredEntry r (m + 1)) =
                ColoredEntry.ofFin (Fin.last (m + 1)) := by ext <;> simp [hc0']
            rw [hof]
            exact bzLinearOrder_lt_ofFin_last fun heq ↦ Fin.castSucc_ne_last
              (s.2.2.1.perm i) (Fin.succ_inj.mp (congrArg ColoredEntry.val heq))
          · obtain ⟨i, rfl⟩ := exists_skipAt_eq pos ha
            obtain ⟨j, rfl⟩ := exists_skipAt_eq pos hb
            rw [insertLastBase_entry_skipAt, insertLastBase_entry_skipAt,
              bzLinearOrder_lt_castSucc_iff]
            have hia := blockIndex_unskipAt_eq ns t ht pos hpos_blk (skipAt pos i) ha
            have hjb := blockIndex_unskipAt_eq ns t ht pos hpos_blk (skipAt pos j) hb
            rw [unskipAt_skipAt] at hia hjb
            exact s.2.2.2.2 i j (Fin.ext (hia.trans ((congrArg Fin.val hblk).trans hjb.symm)))
              ((skipAt_lt_iff pos i j).mp hab)⟩⟩
  left_inv γ := by
    apply Subtype.ext
    dsimp only
    let pos := γ.1.perm.symm (Fin.last m)
    let t := blockIndex ns pos
    have hb := blockOffsets_le_and_lt ns pos
    change blockOffsets ns.1 t ≤ pos.val ∧ pos.val < blockOffsets ns.1 t + ns.1[t] at hb
    simp only [Fin.getElem_fin] at hb
    have hsum := sum_take_mono ns.1 (Nat.succ_le_of_lt t.isLt)
    rw [List.take_length, ← blockOffsets_add_getElem, ns.2] at hsum
    have ht_get : ns.1[t] = ns.1[t.val] := rfl
    rw [ht_get] at hsum
    have hpos_eq : (⟨if (γ.1.colorVec pos).val = 0 then blockOffsets ns.1 t + (ns.1[t] - 1)
          else blockOffsets ns.1 t, by split_ifs <;> omega⟩ : Fin (m + 1)) = pos := by
      ext
      dsimp only
      split_ifs with hc0
      · by_contra hne
        let next : Fin (m + 1) := ⟨pos.val + 1, by omega⟩
        have hnext_blk : blockIndex ns next = t :=
          blockIndex_eq_of_mem ns next t (by dsimp [next]; omega) (by dsimp [next]; omega)
        have hord := γ.2.2 pos next hnext_blk.symm (Fin.lt_def.mpr (Nat.lt_succ_self _))
        have hpos_of : γ.1.entry pos = ColoredEntry.ofFin (Fin.last (m + 1)) := by
          ext <;> simp [pos, hc0]
        rw [hpos_of] at hord
        have hgt := bzLinearOrder_lt_ofFin_last (x := γ.1.entry next) fun heq ↦ by
          have hv : (γ.1.perm next).succ = (Fin.last m).succ := congrArg ColoredEntry.val heq
          have hv' : γ.1.perm next = Fin.last m := Fin.succ_inj.mp hv
          have hp := γ.1.perm.injective (hv'.trans (Equiv.apply_symm_apply _ _).symm)
          have := congrArg Fin.val hp
          dsimp [next] at this
          omega
        exact absurd hord (@lt_asymm _ (bzLinearOrder r (m + 1)).toPreorder _ _ hgt)
      · by_contra hne
        let prev : Fin (m + 1) := ⟨pos.val - 1, by omega⟩
        have hprev_blk : blockIndex ns prev = t :=
          blockIndex_eq_of_mem ns prev t (by dsimp [prev]; omega) (by dsimp [prev]; omega)
        have hord := γ.2.2 prev pos hprev_blk (Fin.lt_def.mpr (by dsimp [prev]; omega))
        have hpos_ent : γ.1.entry pos = ColoredEntry.posEntry (Fin.last m) (γ.1.colorVec pos) := by
          ext <;> simp [pos]
        rw [hpos_ent] at hord
        have hprev_ne : γ.1.perm prev ≠ Fin.last m := fun heq ↦ by
          have hp := γ.1.perm.injective (heq.trans (Equiv.apply_symm_apply _ _).symm)
          have := congrArg Fin.val hp
          dsimp [prev] at this
          omega
        have hprev_lt : (γ.1.entry prev).val.val < m + 1 := by
          have := (γ.1.perm prev).isLt
          have hvn : (γ.1.perm prev).val ≠ m := fun h ↦ hprev_ne (Fin.ext h)
          simp only [ColoredPerm.entry_val_val]
          omega
        exact absurd hord (@lt_asymm _ (bzLinearOrder r (m + 1)).toPreorder _ _
          (bzLinearOrder_posEntry_last_lt (Nat.pos_of_ne_zero hc0) hprev_lt))
    rw [hpos_eq]
    exact insertLastBase_deleteLastBase γ.1
  right_inv s := by
    rcases s with ⟨⟨t, ht⟩, ⟨⟨c, hc⟩, ⟨γ', hγ'⟩⟩⟩
    have hpos_symm :
        ∀ pos : Fin (m + 1), (insertLastBase pos c γ').perm.symm (Fin.last m) = pos :=
      fun pos ↦ (insertLastBase pos c γ').perm.injective (by simp [insertLastBase_perm_pos])
    let posVal := if c.val = 0 then blockOffsets ns.1 t + (ns.1[t] - 1) else blockOffsets ns.1 t
    have hpos_lt : posVal < m + 1 := by
      have hsum := sum_take_mono ns.1 (Nat.succ_le_of_lt t.isLt)
      rw [List.take_length, ← blockOffsets_add_getElem, ns.2] at hsum
      have ht_get : ns.1[t] = ns.1[t.val] := rfl
      rw [ht_get] at ht hsum
      dsimp only [posVal]
      split_ifs <;> omega
    let pos : Fin (m + 1) := ⟨posVal, hpos_lt⟩
    have ht_val : blockIndex ns ((insertLastBase pos c γ').perm.symm (Fin.last m)) = t := by
      rw [hpos_symm]
      refine blockIndex_eq_of_mem ns pos t ?_ ?_ <;>
        (dsimp only [pos, posVal]
         have ht_get : ns.1[t] = ns.1[t.val] := rfl
         rw [ht_get] at ht
         split_ifs <;> omega)
    have ht_eq : (⟨blockIndex ns ((insertLastBase pos c γ').perm.symm (Fin.last m)), by
            have hb := blockOffsets_le_and_lt ns ((insertLastBase pos c γ').perm.symm (Fin.last m))
            change blockOffsets ns.1 (blockIndex ns _) ≤ _ ∧ _ < _ + ns.1[blockIndex ns _] at hb
            omega⟩ : {t : Fin ns.1.length // 0 < ns.1[t]}) = ⟨t, ht⟩ :=
      Subtype.ext ht_val
    exact sigma_pair_subtype_eq
      (P := fun u : {t : Fin ns.1.length // 0 < ns.1[t]} ↦ fun c : Fin r ↦ u.1.val = 0 → c.val = 0)
      (Q := fun u : {t : Fin ns.1.length // 0 < ns.1[t]} ↦ fun γ'' : ColoredPerm r m ↦
        γ'' ∈ GammaBlockSet (bzLinearOrder r m) (ns.decAt u.1 u.2))
      ht_eq (by simp [insertLastBase]) (deleteLastBase_insertLastBase pos c γ')

private theorem compGenPoly_bz_succ (R : Type*) [CommRing R] {r m : ℕ} [NeZero r]
    (ns : CompList (m + 1)) :
    compGenPoly R (bzLinearOrder r (m + 1)) ns =
      let p : MvPolynomial (Fin 2) R := MvPolynomial.X 0
      let a : MvPolynomial (Fin 2) R := MvPolynomial.X 1
      ∑ t : {t : Fin ns.1.length // 0 < ns.1[t]}, (p ^ (ns.1.drop (t.1.val + 1)).sum +
          (if t.1.val = 0 then 0
           else (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) * p ^ (ns.1.take t.1.val).sum)) *
          compGenPoly R (bzLinearOrder r m) (ns.decAt t.1 t.2) := by
  let p : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let a : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  rw [compGenPoly_eq_sum_gamma]
  change (∑ γ : {γ : ColoredPerm r (m + 1) // γ ∈ GammaBlockSet (bzLinearOrder r (m + 1)) ns},
    p ^ len (bzLinearOrder r (m + 1)) γ.1 * a ^ γ.1.colWeight) = _
  rw [Fintype.sum_equiv (bzLastBaseEquiv ns) _
      (fun s ↦ p ^ len (bzLinearOrder r (m + 1)) ((bzLastBaseEquiv ns).symm s).1 *
        a ^ ((bzLastBaseEquiv ns).symm s).1.colWeight) (fun γ ↦ by simp), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hc0_mem : (⟨0, fun _ ↦ rfl⟩ : {c : Fin r // t.1.val = 0 → c.val = 0}) ∈ Finset.univ :=
    Finset.mem_univ _
  have hsplit_c :
      (∑ c : {c : Fin r // t.1.val = 0 → c.val = 0},
        ∑ γ' : {γ' : ColoredPerm r m // γ' ∈ GammaBlockSet (bzLinearOrder r m) (ns.decAt t.1 t.2)},
          p ^ len (bzLinearOrder r (m + 1)) ((bzLastBaseEquiv ns).symm ⟨t, (c, γ')⟩).1 *
            a ^ ((bzLastBaseEquiv ns).symm ⟨t, (c, γ')⟩).1.colWeight) =
      (∑ γ' : {γ' : ColoredPerm r m // γ' ∈ GammaBlockSet (bzLinearOrder r m) (ns.decAt t.1 t.2)},
        p ^ (ns.1.drop (t.1.val + 1)).sum *
          (p ^ len (bzLinearOrder r m) γ'.1 * a ^ γ'.1.colWeight)) +
      (if t.1.val = 0 then 0
       else ∑ j ∈ Finset.Ico 1 r,
         ∑ γ' : {γ' : ColoredPerm r m // γ' ∈ GammaBlockSet (bzLinearOrder r m) (ns.decAt t.1 t.2)},
           a ^ j * p ^ (j + m) * p ^ (ns.1.take t.1.val).sum *
             (p ^ len (bzLinearOrder r m) γ'.1 * a ^ γ'.1.colWeight)) := by
    rw [← Finset.add_sum_erase _ _ hc0_mem]
    congr 1
    · refine Finset.sum_congr rfl fun γ' _ ↦ ?_
      dsimp [bzLastBaseEquiv]
      rw [len_insertLastBase, colWeight_insertLastBase]
      have hdrop :
          m - (blockOffsets ns.1 t.1 + (ns.1[t.1.val] - 1)) = (ns.1.drop (t.1.val + 1)).sum := by
        have hsp := List.sum_take_add_sum_drop ns.1 (t.1.val + 1)
        rw [← blockOffsets_add_getElem, ns.2] at hsp
        have ht_get : ns.1[t.1] = ns.1[t.1.val] := rfl
        rw [ht_get] at hsp
        have := t.2
        omega
      simp only [Fin.val_zero, ↓reduceIte, zero_add]
      rw [hdrop, pow_add]
      ring
    · split_ifs with ht0
      · have hemp :
            Finset.univ.erase (⟨0, fun _ ↦ rfl⟩ : {c : Fin r // t.1.val = 0 → c.val = 0}) = ∅ := by
          ext c
          simp only [Finset.mem_erase, ne_eq, Subtype.ext_iff, Fin.ext_iff, Fin.val_zero,
            Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
          exact c.2 ht0
        rw [hemp, Finset.sum_empty]
      · refine Finset.sum_bij (fun (c : {c : Fin r // t.1.val = 0 → c.val = 0}) _ ↦ c.1.val)
          (fun c hc ↦ Finset.mem_Ico.mpr
            ⟨Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hc).1 (Subtype.ext (Fin.ext h0)),
             c.1.isLt⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
          (fun j hj ↦ ⟨⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, fun h0 ↦ absurd h0 ht0⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ by
              have := congrArg (fun x : {c : Fin r // _} ↦ x.1.val) h
              dsimp at this
              have := (Finset.mem_Ico.mp hj).1
              omega, Finset.mem_univ _⟩, rfl⟩)
          (fun c hc ↦ by
            have hne : c.1.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hc).1 (Subtype.ext (Fin.ext h0))
            refine Finset.sum_congr rfl fun γ' _ ↦ ?_
            dsimp [bzLastBaseEquiv]
            rw [len_insertLastBase, colWeight_insertLastBase]
            simp only [hne, ↓reduceIte, blockOffsets_def, pow_add]
            ring)
  rw [hsplit_c, compGenPoly_eq_sum_gamma]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, add_mul, ite_mul, zero_mul]
  simp only [p, a]

private lemma headD_set_of_ne_zero :
    ∀ (l : List ℕ) (i : ℕ), i ≠ 0 → ∀ (v : ℕ), (l.set i v).headD 0 = l.headD 0
  | [], _, _, _ => rfl
  | _ :: _, 0, hi, _ => absurd rfl hi
  | _ :: _, _ + 1, _, _ => rfl

/-- Generating polynomial factorization over any positive-dominant ordering `O`:
$\sum_{f \in \mathbb{N}_0^{r,n}(\underline{n})} p^{\mathrm{inv}_{\mathcal{O}}(f)}
a^{\mathrm{col}(f)}$
equals $\prod_{i = n_0}^{n - 1} \left(1 + \sum_{j = 1}^{r - 1} a^j p^{j + i}\right)
\begin{bmatrix} n \\ n_0, n_1, \dots, n_k \end{bmatrix}_p$. -/
theorem compGenPoly_eq_prod_mul_qMultinomial (R : Type*) [CommRing R] {r n : ℕ} [NeZero r]
    {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O) (ns : CompList n) :
    compGenPoly R O ns =
      (∏ i ∈ Finset.Ico (ns.1.headD 0) n,
        (1 + ∑ j ∈ Finset.Ico 1 r, MvPolynomial.X 1 ^ j * MvPolynomial.X 0 ^ (j + i))) *
        qMultinomial (MvPolynomial.X 0) ns.1 := by
  rw [compGenPoly_eq_bz R hO ns]
  induction n with
  | zero =>
    rw [compGenPoly_eq_sum_gamma]
    let γ₀ : {γ : ColoredPerm r 0 // γ ∈ GammaBlockSet (bzLinearOrder r 0) ns} :=
      ⟨⟨1, fun i ↦ Fin.elim0 i⟩, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    have huniv :
        (Finset.univ : Finset {γ : ColoredPerm r 0 // γ ∈ GammaBlockSet (bzLinearOrder r 0) ns}) =
          {γ₀} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext
      ext i <;> exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton]
    rw [len_def, inv_def, ColoredPerm.colWeight_def, qMultinomial_eq_one_of_sum_eq_zero _ ns.2]
    simp [γ₀]
  | succ m ih =>
    rw [compGenPoly_bz_succ]
    dsimp only
    let p : MvPolynomial (Fin 2) R := MvPolynomial.X 0
    let a : MvPolynomial (Fin 2) R := MvPolynomial.X 1
    let F : ℕ → MvPolynomial (Fin 2) R := fun i ↦ 1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + i)
    let h0 : ℕ := ns.1.headD 0
    have hh0_le : h0 ≤ m + 1 := by
      cases hns : ns.1 with
      | nil => simp [h0, hns]
      | cons x xs =>
        have hs := ns.2
        simp only [hns, List.sum_cons] at hs
        simp only [h0, hns, List.headD_cons]
        omega
    rcases eq_or_lt_of_le hh0_le with hh0_eq | hh0_lt
    · rcases ns with ⟨nsList, hnsSum⟩
      cases nsList with
      | nil => simp at hnsSum
      | cons x xs =>
        simp only [List.sum_cons] at hnsSum
        simp only [h0, List.headD_cons] at hh0_eq
        have hxs0 : xs.sum = 0 := by omega
        have ht0 : (⟨0, by simp⟩ : Fin (x :: xs).length) ∈
            Finset.univ.filter (fun t : Fin (x :: xs).length ↦ 0 < (x :: xs)[t]) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin,
            List.getElem_cons_zero]
          omega
        have huniq : ∀ t : {t : Fin (x :: xs).length // 0 < (x :: xs)[t]},
            t = ⟨⟨0, by simp⟩, by simpa using (by omega : 0 < x)⟩ := by
          rintro ⟨⟨tv, htv⟩, hpos⟩
          apply Subtype.ext
          apply Fin.ext
          dsimp only
          cases tv with
          | zero => rfl
          | succ tv' =>
            simp only [Fin.getElem_fin, List.getElem_cons_succ] at hpos
            have := List.le_sum_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ htv))
            omega
        have huniv_t : (Finset.univ : Finset {t : Fin (x :: xs).length // 0 < (x :: xs)[t]}) =
              {⟨⟨0, by simp⟩, by simpa using (by omega : 0 < x)⟩} := by ext t; simp [huniq t]
        rw [huniv_t, Finset.sum_singleton]
        have hdrop0 : ((x :: xs).drop (0 + 1)).sum = 0 := by simp [hxs0]
        simp only [↓reduceIte, hdrop0, pow_zero, add_zero, one_mul]
        rw [ih (isPositiveDominant_bzLinearOrder r m)]
        have hset_head : ((CompList.decAt (⟨x :: xs, hnsSum⟩ : CompList (m + 1)) ⟨0, by simp⟩
            (by simpa using (by omega : 0 < x))).1).headD 0 = m := by
          simp only [CompList.decAt, List.set_cons_zero, List.getElem_cons_zero, List.headD_cons]
          omega
        rw [hset_head, Finset.Ico_self, Finset.prod_empty, one_mul]
        have hpas := qMultinomial_pascal_right p (x :: xs) (by simp only [List.sum_cons]; omega)
        rw [Finset.sum_eq_single ⟨0, by simp⟩
          (fun t ht hne ↦ by
            exfalso
            apply hne
            apply Fin.ext
            dsimp only
            have hpos := (Finset.mem_filter.mp ht).2
            cases hv : t.val with
            | zero => rfl
            | succ tv' =>
              have htv : tv' < xs.length := by have := t.isLt; simp [hv] at this; omega
              simp only [Fin.getElem_fin, hv, List.getElem_cons_succ] at hpos
              have := List.le_sum_of_mem (List.getElem_mem htv)
              omega)
          (fun hnot ↦ absurd ht0 hnot)] at hpas
        simp only [hdrop0, pow_zero, one_mul] at hpas
        rw [Finset.Ico_eq_empty_of_le (by simp [hh0_eq]), Finset.prod_empty, one_mul, hpas]
        rfl
    · have hh0_m : h0 ≤ m := Nat.lt_succ_iff.mp hh0_lt
      have hsplit_t :
          (∑ t : {t : Fin ns.1.length // 0 < ns.1[t]}, (p ^ (ns.1.drop (t.1.val + 1)).sum +
              (if t.1.val = 0 then 0 else (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) *
                p ^ (ns.1.take t.1.val).sum)) *
              compGenPoly R (bzLinearOrder r m) (ns.decAt t.1 t.2)) =
          (∏ i ∈ Finset.Ico h0 m, F i) *
            ((∑ t ∈ Finset.univ.filter (fun t : Fin ns.1.length ↦ 0 < ns.1[t]),
                p ^ (ns.1.drop (t.1 + 1)).sum * qMultinomial p (ns.1.set t.1 (ns.1[t] - 1))) +
              (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) *
                (∑ t ∈ Finset.univ.filter (fun t : Fin ns.1.length ↦ 0 < ns.1[t]),
                  p ^ (ns.1.take t.1).sum * qMultinomial p (ns.1.set t.1 (ns.1[t] - 1)))) := by
        simp only [ih (isPositiveDominant_bzLinearOrder r m), CompList.decAt]
        dsimp only [F]
        have hsum_eq :
            (∑ t : {t : Fin ns.1.length // 0 < ns.1[t]},
              (p ^ (ns.1.drop (t.1.val + 1)).sum + (if t.1.val = 0 then 0
                 else (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) *
                   p ^ (ns.1.take t.1.val).sum)) *
              ((∏ i ∈ Finset.Ico ((ns.1.set t.1.val (ns.1[t.1.val] - 1)).headD 0) m,
                (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + i))) *
                qMultinomial p (ns.1.set t.1.val (ns.1[t.1.val] - 1)))) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin ns.1.length ↦ 0 < ns.1[t]),
              (p ^ (ns.1.drop (t.val + 1)).sum + (if t.val = 0 then 0
                 else (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) *
                   p ^ (ns.1.take t.val).sum)) *
              ((∏ i ∈ Finset.Ico ((ns.1.set t.val (ns.1[t.val] - 1)).headD 0) m,
                (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + i))) *
                qMultinomial p (ns.1.set t.val (ns.1[t.val] - 1))) :=
          Finset.sum_bij (fun t _ ↦ t.1)
            (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun t ht ↦ ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_eq]
        rcases Nat.eq_zero_or_pos h0 with hh0 | hh_pos
        · have h0_not : ∀ t : Fin ns.1.length, 0 < ns.1[t] → t.val ≠ 0 := by
            intro t ht htv
            cases hns : ns.1 with
            | nil => rw [hns] at t; exact Fin.elim0 t
            | cons x xs =>
              have : ns.1[t] = x := by simp [hns, htv]
              simp only [h0, hns, List.headD_cons] at hh0
              omega
          simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hne := h0_not t (Finset.mem_filter.mp ht).2
          rw [headD_set_of_ne_zero ns.1 t.val hne _, ← show h0 = ns.1.headD 0 from rfl, hh0,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          simp only [Fin.getElem_fin]
          ring
        · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hh_pos.ne'
          rcases ns with ⟨nsList, hnsSum⟩
          cases nsList with
          | nil => simp [h0] at hd
          | cons x xs =>
            simp only [h0, List.headD_cons] at hd
            subst hd
            simp only [h0, List.headD_cons] at hh0_m
            have h0m : (⟨0, by simp⟩ : Fin ((d + 1) :: xs).length) ∈
                Finset.univ.filter (fun t : Fin ((d + 1) :: xs).length ↦
                  0 < ((d + 1) :: xs)[t]) := by
              simp
            have hxs_sum : xs.sum = m - d := by simp only [List.sum_cons] at hnsSum; omega
            rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h0m,
              ← Finset.add_sum_erase _ _ h0m]
            have h0_lhs :
                (p ^ (((d + 1) :: xs).drop (0 + 1)).sum +
                  (if (0 : ℕ) = 0 then 0 else (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) *
                    p ^ (((d + 1) :: xs).take 0).sum)) *
                  ((∏ i ∈ Finset.Ico ((((d + 1) :: xs).set 0 (((d + 1) :: xs)[0] - 1)).headD 0) m,
                    F i) * qMultinomial p (((d + 1) :: xs).set 0 (((d + 1) :: xs)[0] - 1))) =
                (∏ i ∈ Finset.Ico (d + 1) m, F i) * (p ^ (((d + 1) :: xs).drop (0 + 1)).sum *
                    qMultinomial p (((d + 1) :: xs).set 0 (((d + 1) :: xs)[0] - 1)) +
                    (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) *
                      (p ^ (((d + 1) :: xs).take 0).sum *
                        qMultinomial p (((d + 1) :: xs).set 0 (((d + 1) :: xs)[0] - 1)))) := by
              have hset0 : ((d + 1) :: xs).set 0 (((d + 1) :: xs)[0] - 1) = d :: xs := by simp
              have hIco : Finset.Ico d m = insert d (Finset.Ico (d + 1) m) := by
                ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hbot : ∏ i ∈ Finset.Ico d m, F i = F d * ∏ i ∈ Finset.Ico (d + 1) m, F i := by
                rw [hIco, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
              have hFd :
                  p ^ xs.sum * F d = p ^ xs.sum + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m) := by
                simp only [F, mul_add, mul_one, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hexp : xs.sum + (j + d) = j + m := by omega
                calc p ^ xs.sum * (a ^ j * p ^ (j + d))
                    = a ^ j * (p ^ xs.sum * p ^ (j + d)) := by ring
                  _ = a ^ j * p ^ (xs.sum + (j + d)) := by rw [← pow_add]
                  _ = a ^ j * p ^ (j + m) := by rw [hexp]
              simp only [hset0, List.drop_succ_cons, List.drop_zero, List.take_zero, List.sum_nil,
                pow_zero, one_mul, List.headD_cons, ↓reduceIte, add_zero]
              dsimp only [F] at hbot hFd ⊢
              rw [hbot, ← mul_assoc (p ^ xs.sum) _, ← mul_assoc (p ^ xs.sum) _, hFd]
              ring
            rw [h0_lhs]
            simp only [Finset.mul_sum, mul_add]
            suffices hrem :
                (∑ x ∈ (Finset.univ.filter (fun t : Fin ((d + 1) :: xs).length ↦
                    0 < ((d + 1) :: xs)[t])).erase ⟨0, by simp⟩,
                  (p ^ (((d + 1) :: xs).drop (x.val + 1)).sum +
                      if x.val = 0 then 0
                      else (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) *
                        p ^ (((d + 1) :: xs).take x.val).sum) *
                    ((∏ i ∈ Finset.Ico
                          ((((d + 1) :: xs).set x.val (((d + 1) :: xs)[x.val] - 1)).headD 0) m,
                        (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + i))) *
                      qMultinomial p (((d + 1) :: xs).set x.val (((d + 1) :: xs)[x.val] - 1)))) =
                (∑ i ∈ (Finset.univ.filter (fun t : Fin ((d + 1) :: xs).length ↦
                    0 < ((d + 1) :: xs)[t])).erase ⟨0, by simp⟩,
                  (∏ k ∈ Finset.Ico h0 m, (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + k))) *
                    (p ^ (((d + 1) :: xs).drop (i.val + 1)).sum *
                      qMultinomial p (((d + 1) :: xs).set i.val (((d + 1) :: xs)[i.val] - 1)))) +
                (∑ i ∈ (Finset.univ.filter (fun t : Fin ((d + 1) :: xs).length ↦
                    0 < ((d + 1) :: xs)[t])).erase ⟨0, by simp⟩,
                  (∏ k ∈ Finset.Ico h0 m, (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + k))) *
                    ((∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) *
                      (p ^ (((d + 1) :: xs).take i.val).sum *
                        qMultinomial p
                          (((d + 1) :: xs).set i.val (((d + 1) :: xs)[i.val] - 1))))) by
              rw [hrem]
              simp only [F, h0, List.headD_cons, Nat.succ_eq_add_one, Fin.getElem_fin]
              ring
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hne : t.val ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h0')
            have hhead' :
                (((d + 1) :: xs).set t.val (((d + 1) :: xs)[t.val] - 1)).headD 0 = d + 1 := by
              rw [headD_set_of_ne_zero ((d + 1) :: xs) t.val hne _]
              simp
            rw [hhead', ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
            simp only [h0, List.headD_cons, Nat.succ_eq_add_one]
            ring
      rw [hsplit_t, ← qMultinomial_pascal_right p ns.1 (by have := ns.2; omega),
        ← qMultinomial_pascal_left p ns.1 (by have := ns.2; omega)]
      have htop : ∏ i ∈ Finset.Ico h0 (m + 1), F i = F m * ∏ i ∈ Finset.Ico h0 m, F i := by
        rw [Finset.prod_Ico_succ_top hh0_m F, mul_comm]
      change (∏ i ∈ Finset.Ico h0 m, F i) *
        (qMultinomial p ns.1 + (∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) * qMultinomial p ns.1) =
        (∏ i ∈ Finset.Ico h0 (m + 1), F i) * qMultinomial p ns.1
      rw [htop]
      dsimp only [F]
      ring

end BZCompGenPoly

end Papers.arxiv_2408_13941
