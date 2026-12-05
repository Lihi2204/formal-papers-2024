module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.Appendix
public import Papers.arxiv_2410_11292.Semigroup

/-!
# Irreducible Quantification of Interaction `(D)` and Equivalence Separation

Proves that the five-state interaction `interactionD` (`subfig:ireq-d`, `irrq.tex:156-211`) is
irreducibly quantified by embedding `interactionSemigroup interactionD` injectively as the degree-4
Veronese subsemigroup of `Multiplicative ℕ × Multiplicative ℕ`, completing both directions of
`main.tex:687-692` (`exists_equivalent_irreq_and_not_irreq`) and providing a non-degenerate
five-state witness satisfying all hypotheses of `thm:ccpcs-is-irred-q` and `thm:decidable`.

## Main declarations

- `Papers.arxiv_2410_11292.interactionD_isSwapSymmetric`: site-swap symmetry of `interactionD`.
- `Papers.arxiv_2410_11292.interactionD_cancel_and_powerCancel`: cancellativity and
  power-cancellativity of `interactionSemigroup interactionD`.
- `Papers.arxiv_2410_11292.interactionD_isIrreduciblyQuantified`: `interactionD` is irreducibly
  quantified (`subfig:ireq-d`, `main.tex:688-690`).
- `Papers.arxiv_2410_11292.exists_equivalent_irreq_and_not_irreq`: equivalence of interactions
  does not preserve irreducible quantification (`main.tex:688-692`).

## Source correspondence

- `main.tex:687-692`, `irrq.tex:156-211` (`subfig:ireq-d`):
  `interactionD_isIrreduciblyQuantified`, `exists_equivalent_irreq_and_not_irreq`.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

private abbrev gD (i : Fin 5) : interactionSemigroup interactionD :=
  PresentedSemigroup.of (interactionRels interactionD) i

private def uWeight : Fin 5 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | 3 => 4
  | 4 => 0

private lemma uWeight_le_four (i : Fin 5) : uWeight i ≤ 4 := by
  fin_cases i <;> decide

private lemma uWeight_arc_eq {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ interactionDArcs)
    (hi : e.1.1 < 5) (hj : e.1.2 < 5) (hk : e.2.1 < 5) (hl : e.2.2 < 5) :
    uWeight ⟨e.1.1, hi⟩ + uWeight ⟨e.1.2, hj⟩ =
      uWeight ⟨e.2.1, hk⟩ + uWeight ⟨e.2.2, hl⟩ := by
  have hall : interactionDArcs.all (fun e ↦
      if h : e.1.1 < 5 ∧ e.1.2 < 5 ∧ e.2.1 < 5 ∧ e.2.2 < 5 then
        decide (uWeight ⟨e.1.1, h.1⟩ + uWeight ⟨e.1.2, h.2.1⟩ =
          uWeight ⟨e.2.1, h.2.2.1⟩ + uWeight ⟨e.2.2, h.2.2.2⟩)
      else false) = true := by
    rw [interactionDArcs_def]; decide
  have h1 := List.all_eq_true.mp hall e he
  simpa [hi, hj, hk, hl] using h1

private def uHom : interactionSemigroup interactionD →ₙ* Multiplicative ℕ :=
  PresentedSemigroup.lift (fun i ↦ Multiplicative.ofAdd (uWeight i)) (by
    rintro _ _ huv
    obtain ⟨i, j, k, l, hadj, hEq⟩ := mem_interactionRels_iff.mp huv
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    rw [interactionD_def, ofArcList_adj] at hadj
    simp only [map_mul, FreeSemigroup.lift_of, ← ofAdd_add]
    congr 1
    rcases hadj.2 with hm | hm
    · exact uWeight_arc_eq hm i.2 j.2 k.2 l.2
    · exact (uWeight_arc_eq hm k.2 l.2 i.2 j.2).symm)

private noncomputable def nfD : ℕ → ℕ → interactionSemigroup interactionD
  | 0, 0 => gD 4
  | 0, 1 => gD 2
  | 0, 2 => gD 0
  | 0, 3 => gD 1
  | 0, _ => gD 3
  | m + 1, a => if 4 ≤ a then nfD m (a - 4) * gD 3 else nfD m a * gD 4

private lemma gD_rel (a b c d : Fin 5) (hne : (a, b) ≠ (c, d))
    (hmem : ((a.1, b.1), (c.1, d.1)) ∈ interactionDArcs) :
    gD a * gD b = gD c * gD d :=
  PresentedSemigroup.mk_eq_mk_of_mem <| mem_interactionRels_iff.mpr
    ⟨a, b, c, d, by rw [interactionD_def, ofArcList_adj]; exact ⟨hne, Or.inl hmem⟩, rfl⟩

private lemma nfD_zero_mul (a : ℕ) (ha : a ≤ 4) (i : Fin 5) :
    nfD 0 a * gD i = nfD 1 (a + uWeight i) := by
  let _ : CommSemigroup (interactionSemigroup interactionD) :=
    commSemigroupOfExchangeable interactionD_isExchangeable
  have r00_12 : gD 0 * gD 0 = gD 1 * gD 2 :=
    gD_rel 0 0 1 2 (by decide) (by rw [interactionDArcs_def]; decide)
  have r12_34 : gD 1 * gD 2 = gD 3 * gD 4 :=
    gD_rel 1 2 3 4 (by decide) (by rw [interactionDArcs_def]; decide)
  have r01_23 : gD 0 * gD 1 = gD 2 * gD 3 :=
    gD_rel 0 1 2 3 (by decide) (by rw [interactionDArcs_def]; decide)
  have r02_14 : gD 0 * gD 2 = gD 1 * gD 4 :=
    gD_rel 0 2 1 4 (by decide) (by rw [interactionDArcs_def]; decide)
  have r03_11 : gD 0 * gD 3 = gD 1 * gD 1 :=
    gD_rel 0 3 1 1 (by decide) (by rw [interactionDArcs_def]; decide)
  have r04_22 : gD 0 * gD 4 = gD 2 * gD 2 :=
    gD_rel 0 4 2 2 (by decide) (by rw [interactionDArcs_def]; decide)
  have hf0 : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
  have hf1 : (⟨1, by omega⟩ : Fin 5) = 1 := rfl
  have hf2 : (⟨2, by omega⟩ : Fin 5) = 2 := rfl
  have hf3 : (⟨3, by omega⟩ : Fin 5) = 3 := rfl
  have hf4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
  interval_cases a <;> fin_cases i <;>
    simp only [nfD, uWeight, hf0, hf1, hf2, hf3, hf4, Nat.reduceAdd, Nat.reduceLeDiff,
      ↓reduceIte, Nat.reduceSub]
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact (mul_comm _ _).trans r02_14
  · exact (mul_comm _ _).trans (r12_34.trans (mul_comm _ _))
  · exact r04_22.symm
  · exact r00_12.trans (r12_34.trans (mul_comm _ _))
  · exact r01_23
  · exact r02_14
  · exact (mul_comm _ _).trans r01_23
  · exact r03_11.symm
  · exact r12_34.trans (mul_comm _ _)
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact mul_comm _ _

private lemma nfD_mul_gen (m : ℕ) :
    ∀ {a : ℕ}, a ≤ 4 * (m + 1) → ∀ i : Fin 5,
      nfD m a * gD i = nfD (m + 1) (a + uWeight i) := by
  let _ : CommSemigroup (interactionSemigroup interactionD) :=
    commSemigroupOfExchangeable interactionD_isExchangeable
  induction m with
  | zero => intro a ha i; exact nfD_zero_mul a ha i
  | succ m ih =>
    intro a ha i
    have hui : uWeight i ≤ 4 := uWeight_le_four i
    by_cases ha4 : 4 ≤ a
    · have hsub : a - 4 ≤ 4 * (m + 1) := by omega
      have hge : 4 ≤ a + uWeight i := by omega
      have heq_sub : a + uWeight i - 4 = a - 4 + uWeight i := by omega
      calc nfD (m + 1) a * gD i
          = (nfD m (a - 4) * gD 3) * gD i := by simp [nfD, ha4]
        _ = (nfD m (a - 4) * gD i) * gD 3 := by ac_rfl
        _ = nfD (m + 1) (a - 4 + uWeight i) * gD 3 := by rw [ih hsub i]
        _ = nfD (m + 2) (a + uWeight i) := by simp [nfD, hge, heq_sub]
    · have hlt : a ≤ 4 * (m + 1) := by omega
      calc nfD (m + 1) a * gD i
          = (nfD m a * gD 4) * gD i := by simp [nfD, ha4]
        _ = (nfD m a * gD i) * gD 4 := by ac_rfl
        _ = nfD (m + 1) (a + uWeight i) * gD 4 := by rw [ih hlt i]
        _ = nfD (m + 2) (a + uWeight i) := by
          by_cases hb4 : 4 ≤ a + uWeight i
          · have hblt : ¬ 4 ≤ a + uWeight i - 4 := by omega
            simp only [nfD, hb4, hblt, ↓reduceIte]
            ac_rfl
          · simp [nfD, hb4]

private lemma eq_nfD_of_elem (x : interactionSemigroup interactionD) :
    x = nfD (Multiplicative.toAdd (interactionLen interactionD x) - 1)
      (Multiplicative.toAdd (uHom x)) ∧
      Multiplicative.toAdd (uHom x) ≤
        4 * Multiplicative.toAdd (interactionLen interactionD x) := by
  let _ : CommSemigroup (interactionSemigroup interactionD) :=
    commSemigroupOfExchangeable interactionD_isExchangeable
  induction x using PresentedSemigroup.inductionOn with | h w =>
  induction w using FreeSemigroup.recOnMul with
  | ih1 i =>
    have hui : uWeight i ≤ 4 := uWeight_le_four i
    refine ⟨?_, ?_⟩
    · change gD i = nfD 0 (uWeight i)
      fin_cases i <;> rfl
    · simpa [uHom] using hui
  | ih2 i w _ ihw =>
    obtain ⟨hw_eq, hw_le⟩ := ihw
    have hlen_pos : 1 ≤ Multiplicative.toAdd
        (interactionLen interactionD (PresentedSemigroup.mk _ w)) :=
      one_le_interactionLen interactionD _
    let m := Multiplicative.toAdd (interactionLen interactionD (PresentedSemigroup.mk _ w)) - 1
    have hm : m + 1 =
        Multiplicative.toAdd (interactionLen interactionD (PresentedSemigroup.mk _ w)) := by omega
    have hw_le' : Multiplicative.toAdd (uHom (PresentedSemigroup.mk _ w)) ≤ 4 * (m + 1) := by
      rwa [hm]
    refine ⟨?_, ?_⟩
    · rw [map_mul, PresentedSemigroup.mk_of, mul_comm (gD i),
        map_mul, toAdd_mul, map_mul, toAdd_mul, ← hm]
      change PresentedSemigroup.mk _ w * gD i =
        nfD ((m + 1) + 1 - 1) (Multiplicative.toAdd (uHom (PresentedSemigroup.mk _ w)) + uWeight i)
      conv_lhs => rw [hw_eq]
      rw [show (m + 1) + 1 - 1 = m + 1 by omega]
      exact nfD_mul_gen m hw_le' i
    · rw [map_mul, map_mul, toAdd_mul, map_mul, toAdd_mul]
      have hui : uWeight i ≤ 4 := uWeight_le_four i
      change uWeight i + _ ≤ 4 * (1 + _)
      omega

/-- `interactionD` is site-swap symmetric. -/
theorem interactionD_isSwapSymmetric : interactionD.IsSwapSymmetric := by
  have hall : interactionDArcs.all (fun e ↦
      interactionDArcs.elem ((e.1.2, e.1.1), (e.2.2, e.2.1)) ||
        interactionDArcs.elem ((e.2.2, e.2.1), (e.1.2, e.1.1))) = true := by
    rw [interactionDArcs_def]; decide
  rw [Interaction.isSwapSymmetric_iff]
  intro s t s' t' hadj
  rw [interactionD_def, ofArcList_adj] at hadj ⊢
  refine ⟨fun h ↦ hadj.1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1), ?_⟩
  rcases hadj.2 with hm | hm
  · have h1 := List.all_eq_true.mp hall _ hm
    simpa [Bool.or_eq_true, List.elem_eq_mem] using h1
  · have h1 := List.all_eq_true.mp hall _ hm
    have h2 : ((t'.1, s'.1), (t.1, s.1)) ∈ interactionDArcs ∨
        ((t.1, s.1), (t'.1, s'.1)) ∈ interactionDArcs := by
      simpa [Bool.or_eq_true, List.elem_eq_mem] using h1
    exact h2.symm

/-- `interactionSemigroup interactionD` is cancellative and power-cancellative. -/
theorem interactionD_cancel_and_powerCancel :
    IsCancelMul (interactionSemigroup interactionD) ∧
      IsPowerCancellative (interactionSemigroup interactionD) := by
  have hinj {x y : interactionSemigroup interactionD}
      (hlen : interactionLen interactionD x = interactionLen interactionD y)
      (hu : uHom x = uHom y) : x = y := by
    rw [(eq_nfD_of_elem x).1, (eq_nfD_of_elem y).1, hlen, hu]
  have hleft (a b c : interactionSemigroup interactionD) (h : a * b = a * c) : b = c := by
    refine hinj ?_ ?_
    · exact mul_left_cancel (by simpa only [map_mul] using congrArg (interactionLen _) h)
    · exact mul_left_cancel (by simpa only [map_mul] using congrArg uHom h)
  let _ : CommSemigroup (interactionSemigroup interactionD) :=
    commSemigroupOfExchangeable interactionD_isExchangeable
  refine ⟨{ mul_left_cancel := hleft
            mul_right_cancel := fun a b c h ↦
              hleft a b c (by dsimp only at h; rwa [mul_comm b a, mul_comm c a] at h) },
    fun a b n hab ↦ hinj ?_ ?_⟩
  · have h1 := congrArg (fun z ↦ Multiplicative.toAdd (interactionLen interactionD z)) hab
    rw [Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.ppow_eq_pow, Semigroup.ppow_eq_pow,
      toAdd_pow, toAdd_pow] at h1
    exact Multiplicative.toAdd.injective (Nat.eq_of_mul_eq_mul_left n.pos h1)
  · have h1 := congrArg (fun z ↦ Multiplicative.toAdd (uHom z)) hab
    rw [Semigroup.map_ppow, Semigroup.map_ppow, Semigroup.ppow_eq_pow, Semigroup.ppow_eq_pow,
      toAdd_pow, toAdd_pow] at h1
    exact Multiplicative.toAdd.injective (Nat.eq_of_mul_eq_mul_left n.pos h1)

/-- `interactionD` (`subfig:ireq-d`, `irrq.tex:156-211`) is irreducibly quantified. -/
theorem interactionD_isIrreduciblyQuantified : interactionD.IsIrreduciblyQuantified :=
  (isIrreduciblyQuantified_iff_cancel_and_powerCancel
    interactionD_isSeparable interactionD_isExchangeable).mpr interactionD_cancel_and_powerCancel

/-- Equivalence of exchangeable, separable interactions does not preserve irreducible
quantification (`main.tex:688-692`), witnessed by `interactionD` and `interactionDMod` on
`Fin 5`. -/
theorem exists_equivalent_irreq_and_not_irreq :
    ∃ I I' : Interaction (Fin 5),
      I.IsEquivalent I' ∧ I.IsExchangeable ∧ I.IsSeparable ∧
        I'.IsExchangeable ∧ I'.IsSeparable ∧
        I.IsIrreduciblyQuantified ∧ ¬ I'.IsIrreduciblyQuantified :=
  ⟨interactionD, interactionDMod, interactionD_isEquivalent_interactionDMod,
    interactionD_isExchangeable, interactionD_isSeparable,
    interactionDMod_isExchangeable, interactionDMod_isSeparable,
    interactionD_isIrreduciblyQuantified, not_interactionDMod_isIrreduciblyQuantified⟩

end Papers.arxiv_2410_11292
