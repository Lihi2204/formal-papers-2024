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

public import Papers.arxiv_2410_11292.BinomialSemigroup
public import Papers.arxiv_2410_11292.BinomialCertificates
public import PaperLib.RingTheory.Groebner.BinomialReduction
public import Mathlib.Computability.RE

import TauCeti.Computability.RE
import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

/-!
# Constructive Decidability of Cancellativity for Finitely Presented Commutative Semigroups

Constructive `ComputablePred` formalization of Narendran & Ó'Dúnlaing (1989), Theorem 5.8
(`thm:no`, cited in `main.tex:650`), proving soundness and completeness of the primitive recursive
witness predicates `IsCancelWitness` and `NotCancelWitness` via certified Gröbner bases and
`optionLex` colon ideals of pure binomial ideals in `MvPolynomial (Fin n) ℚ`.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open MvPolynomial
open scoped MonomialOrder

private abbrev PairL := List (List ℕ × List ℕ)
private abbrev CertL := List ((List ℕ × List ℕ) × List (List ℕ))

private def pairToFun (d : ℕ) (p : List ℕ × List ℕ) : (Fin d → ℕ) × (Fin d → ℕ) :=
  (fun i ↦ p.1.getD i.1 0, fun i ↦ p.2.getD i.1 0)

private lemma listDivides_iff {d : ℕ} {u e : List ℕ} :
    listDivides d u e = true ↔ MonomialOrder.expDivides (fun i : Fin d ↦ u.getD i.1 0)
      (fun i : Fin d ↦ e.getD i.1 0) = true := by
  rw [listDivides_eq_true_iff, MonomialOrder.expDivides_eq_true_iff]

private lemma listBinomReduce_eq {d fuel : ℕ} (G : PairL) (e : List ℕ) :
    (fun i : Fin d ↦ (listBinomReduce d fuel G e).getD i.1 0) =
      MonomialOrder.binomReduce fuel (G.map (pairToFun d)) (fun i : Fin d ↦ e.getD i.1 0) := by
  have hst (G' : PairL) (cur : List ℕ) :
      (listBinomStep d G' cur).map (fun l (i : Fin d) ↦ l.getD i.1 0) =
        MonomialOrder.binomStep (G'.map (pairToFun d)) (fun i : Fin d ↦ cur.getD i.1 0) := by
    induction G' with
    | nil => rfl
    | cons p ps ih =>
      simp only [listBinomStep_def, List.find?_cons, List.map_cons, MonomialOrder.binomStep_cons,
        pairToFun]
      cases hd : listDivides d p.1 cur with
      | true =>
        simp only [listDivides_iff.1 hd, ↓reduceIte, Option.map_some, Option.some.injEq]
        funext i; simp [listRewrite_def]
      | false =>
        have hf : MonomialOrder.expDivides (fun i : Fin d ↦ p.1.getD i.1 0)
            (fun i : Fin d ↦ cur.getD i.1 0) = false :=
          Bool.eq_false_iff.2 (mt listDivides_iff.2 (Bool.eq_false_iff.1 hd))
        rw [hf]; simpa [listBinomStep_def] using ih
  have hrec (f : ℕ) (x : Fin d → ℕ) : MonomialOrder.binomReduce (f + 1) (G.map (pairToFun d)) x =
      (MonomialOrder.binomStep (G.map (pairToFun d))
        (MonomialOrder.binomReduce f (G.map (pairToFun d)) x)).getD
        (MonomialOrder.binomReduce f (G.map (pairToFun d)) x) := by
    induction f generalizing x with
    | zero =>
      simp only [MonomialOrder.binomReduce_succ, MonomialOrder.binomReduce_zero]
      cases MonomialOrder.binomStep (G.map (pairToFun d)) x <;> rfl
    | succ f ih =>
      simp only [MonomialOrder.binomReduce_succ]
      cases h : MonomialOrder.binomStep (G.map (pairToFun d)) x with
      | none => simp [h]
      | some x' => exact ih x'
  induction fuel with
  | zero => rfl
  | succ f ih =>
    change (fun i : Fin d ↦ ((listBinomStep d G (listBinomReduce d f G e)).getD _).getD i.1 0) = _
    rw [hrec, ← ih, ← hst G (listBinomReduce d f G e)]
    cases listBinomStep d G (listBinomReduce d f G e) <;> rfl

private lemma isIrred_iff {d : ℕ} {G : PairL} {e : List ℕ} :
    isIrred d G e = true ↔ MonomialOrder.binomIrreducible (G.map (pairToFun d))
      (fun i : Fin d ↦ e.getD i.1 0) = true := by
  simp only [isIrred_def, MonomialOrder.binomIrreducible_eq_true_iff, List.all_eq_true,
    Bool.not_eq_true', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    pairToFun, Bool.eq_false_iff, ne_eq, listDivides_iff, MonomialOrder.expDivides_eq_true_iff]

private lemma lexLt_iff {d : ℕ} {v u : List ℕ} :
    lexLt d v u = true ↔
      listToExp d v ≺[(MonomialOrder.lex : MonomialOrder (Fin d))] listToExp d u := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]; simp only [ofLex_toLex]; rw [lexLt_def]
  cases h : (List.range d).find? (fun k ↦ decide (v.getD k 0 ≠ u.getD k 0)) with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists]; intro i ⟨_, hlt⟩
    have hnone := List.find?_eq_none.1 h i.1 (List.mem_range.2 i.2)
    simp only [decide_eq_true_eq, ne_eq, not_not] at hnone
    have hi : (listToExp d v) i = (listToExp d u) i := by
      simp only [listToExp_def, Finsupp.equivFunOnFinite_symm_apply_apply, hnone]
    exact lt_irrefl _ (hi ▸ hlt)
  | some k =>
    have hk_mem : k < d := List.mem_range.1 (List.mem_of_find?_eq_some h)
    have hk_ne : v.getD k 0 ≠ u.getD k 0 := by simpa using List.find?_some h
    have hk_min : ∀ j < k, v.getD j 0 = u.getD j 0 := fun j hj ↦ by
      obtain ⟨_, pfx, sfx, hrange, hnot⟩ := List.find?_eq_some_iff_append.1 h
      have hj_mem : j ∈ List.range d := List.mem_range.2 (hj.trans hk_mem)
      rw [hrange, List.mem_append, List.mem_cons] at hj_mem
      rcases hj_mem with h1 | rfl | h2
      · simpa using hnot j h1
      · exact absurd hj (lt_irrefl _)
      · have hnd : (List.range d).Pairwise (· < ·) := List.pairwise_lt_range
        rw [hrange, List.pairwise_append] at hnd
        exact absurd ((List.pairwise_cons.1 hnd.2.1).1 j h2) (not_lt.2 hj.le)
    simp only [decide_eq_true_eq]
    refine ⟨fun hlt ↦ ⟨⟨k, hk_mem⟩, fun j hj ↦ by
        simp only [listToExp_def, Finsupp.equivFunOnFinite_symm_apply_apply, hk_min j.1 hj],
        by simpa only [listToExp_def, Finsupp.equivFunOnFinite_symm_apply_apply] using hlt⟩, ?_⟩
    rintro ⟨i, hi_eq, hi_lt⟩
    have hik : i.1 = k := by
      rcases lt_trichotomy i.1 k with h1 | h1 | h1
      · exact absurd (hk_min i.1 h1) (ne_of_lt
          (by simpa only [listToExp_def, Finsupp.equivFunOnFinite_symm_apply_apply] using hi_lt))
      · exact h1
      · have heq := hi_eq ⟨k, hk_mem⟩ h1
        simp only [listToExp_def, Finsupp.equivFunOnFinite_symm_apply_apply] at heq
        exact absurd heq hk_ne
    simpa only [listToExp_def, Finsupp.equivFunOnFinite_symm_apply_apply, hik] using hi_lt

private lemma checkGBCert_sound {fuel d : ℕ} {P : PairL} {gCert : CertL}
    (hcert : checkGBCert fuel d P gCert = true) :
    let G := gCert.map Prod.fst
    (∀ p ∈ G, p.1.length = d ∧ p.2.length = d ∧
      listToExp d p.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin d))] listToExp d p.1) ∧
    (MonomialOrder.lex : MonomialOrder (Fin d)).IsGroebnerBasis
      (MonomialOrder.binomSet ℚ (G.map (pairToFun d))) (pureBinomialIdeal ℚ (listPairSet d P)) := by
  intro G
  simp only [checkGBCert_def, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨hentries, hjoin⟩, hsp⟩ := hcert
  have hG_props : ∀ p ∈ G, p.1.length = d ∧ p.2.length = d ∧
      listToExp d p.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin d))] listToExp d p.1 ∧
      PureBinomialEquiv (listPairSet d P) (listToExp d p.1) (listToExp d p.2) := by
    intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨⟨h1, h2⟩, hlt⟩, hch⟩ := hentries e he
    exact ⟨h1, h2, lexLt_iff.1 hlt, isDerivChain_sound hch⟩
  have hrules : ∀ q ∈ G.map (pairToFun d),
      Finsupp.equivFunOnFinite.symm q.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin d))]
        Finsupp.equivFunOnFinite.symm q.1 := by
    rintro _ hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact (hG_props p hp).2.2.1
  have hspan_eq : Ideal.span (MonomialOrder.binomSet ℚ (G.map (pairToFun d))) =
      pureBinomialIdeal ℚ (listPairSet d P) := by
    refine le_antisymm (Ideal.span_le.2 ?_) ?_
    · rintro _ ⟨_, hq, rfl⟩; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact (hG_props p hp).2.2.2.monomial_sub_monomial_mem
    · rw [show pureBinomialIdeal ℚ (listPairSet d P) =
          Ideal.span (MonomialOrder.binomSet ℚ (P.map (pairToFun d))) by
        rw [pureBinomialIdeal_def]; congr 1; ext f
        simp only [Set.mem_image, listPairSet_def, MonomialOrder.mem_binomSet_iff, List.mem_map,
          MonomialOrder.binomPoly_def, pairToFun, listToExp_def]
        constructor <;> (rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩)]
      refine MonomialOrder.span_binomSet_le_of_binomReduce (fuel := fuel) fun q hq ↦ ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      have hsnf : listBinomReduce d fuel G p.1 = listBinomReduce d fuel G p.2 := by
        simpa [sameNormalForm_def] using hjoin p hp
      dsimp only [pairToFun]; rw [← listBinomReduce_eq, ← listBinomReduce_eq, hsnf]
  refine ⟨fun p hp ↦ ⟨(hG_props p hp).1, (hG_props p hp).2.1, (hG_props p hp).2.2.1⟩, ?_⟩
  rw [← hspan_eq]
  refine MonomialOrder.isGroebnerBasis_binomSet_of_sPoly_binomReduce (fuel := fuel) hrules ?_
  intro q₁ hq₁ q₂ hq₂
  obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.1 hq₁; obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.1 hq₂
  have h_eq := congrArg (fun (l : List ℕ) (i : Fin d) ↦ l.getD i.1 0)
    (by simpa [sameNormalForm_def] using hsp p₁ hp₁ p₂ hp₂)
  rw [listBinomReduce_eq, listBinomReduce_eq] at h_eq; dsimp only [pairToFun]
  convert h_eq using 2 <;> (funext i; simp [sPairSide_def, max_comm])

private lemma exists_bound_list {α : Type*} (l : List α) {Q : α → ℕ → Prop}
    (h : ∀ x ∈ l, ∃ k, ∀ f ≥ k, Q x f) : ∃ K, ∀ f ≥ K, ∀ x ∈ l, Q x f := by
  induction l with
  | nil => exact ⟨0, fun _ _ _ hx ↦ nomatch hx⟩
  | cons a l ih =>
    obtain ⟨k₁, hk₁⟩ := h a List.mem_cons_self
    obtain ⟨k₂, hk₂⟩ := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    refine ⟨max k₁ k₂, fun f hf x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hk₁ f ((le_max_left _ _).trans hf)
    · exact hk₂ f ((le_max_right _ _).trans hf) x hx

private lemma exists_fuel_irred {d : ℕ} {G : PairL}
    (hrules : ∀ q ∈ G.map (pairToFun d),
      Finsupp.equivFunOnFinite.symm q.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin d))]
        Finsupp.equivFunOnFinite.symm q.1) (e : List ℕ) :
    ∃ K : ℕ, ∀ f ≥ K, isIrred d G (listBinomReduce d f G e) = true := by
  let R := G.map (pairToFun d)
  have hwf := wellFounded_lt (α := (MonomialOrder.lex (σ := Fin d)).syn)
  have haux : ∀ s : (MonomialOrder.lex (σ := Fin d)).syn, ∀ x : Fin d → ℕ,
      MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm x) = s →
      ∃ k, MonomialOrder.binomIrreducible R (MonomialOrder.binomReduce k R x) = true := by
    intro s; induction s using hwf.induction with | h s ih =>
    intro x rfl
    cases hstep : MonomialOrder.binomStep R x with
    | none => exact ⟨0, by simp [MonomialOrder.binomIrreducible_def, hstep]⟩
    | some x' =>
      obtain ⟨q, hq, hle, rfl⟩ := MonomialOrder.exists_mem_of_binomStep_eq_some hstep
      have h1 : Finsupp.equivFunOnFinite.symm x - Finsupp.equivFunOnFinite.symm q.1 +
          Finsupp.equivFunOnFinite.symm q.1 = Finsupp.equivFunOnFinite.symm x :=
        tsub_add_cancel_of_le fun i ↦ hle i
      have h2 : Finsupp.equivFunOnFinite.symm (fun i ↦ x i - q.1 i + q.2 i) =
          Finsupp.equivFunOnFinite.symm x - Finsupp.equivFunOnFinite.symm q.1 +
            Finsupp.equivFunOnFinite.symm q.2 := by ext i; simp
      have hlt : Finsupp.equivFunOnFinite.symm (fun i ↦ x i - q.1 i + q.2 i) ≺[MonomialOrder.lex]
          Finsupp.equivFunOnFinite.symm x := by
        calc MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm (fun i ↦ x i - q.1 i + q.2 i))
            = MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm x -
                Finsupp.equivFunOnFinite.symm q.1) +
              MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm q.2) := by rw [h2, map_add]
          _ < MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm x -
                Finsupp.equivFunOnFinite.symm q.1) +
              MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm q.1) := by
                gcongr; exact hrules q hq
          _ = MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm x) := by rw [← map_add, h1]
      obtain ⟨k, hk⟩ := ih _ hlt _ rfl
      exact ⟨k + 1, by simpa [MonomialOrder.binomReduce_succ, hstep] using hk⟩
  obtain ⟨k, hk⟩ := haux _ (fun i ↦ e.getD i.1 0) rfl
  have hstab : ∀ a b (x : Fin d → ℕ), MonomialOrder.binomReduce (a + b) R x =
      MonomialOrder.binomReduce b R (MonomialOrder.binomReduce a R x) := fun a ↦ by
    induction a with
    | zero => simp
    | succ a ih =>
      intro b x; rw [Nat.succ_add, MonomialOrder.binomReduce_succ, MonomialOrder.binomReduce_succ]
      cases h : MonomialOrder.binomStep R x with
      | none => simp [MonomialOrder.binomReduce_of_binomStep_eq_none _ h]
      | some x' => exact ih b x'
  refine ⟨k, fun f hf ↦ isIrred_iff.2 ?_⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [listBinomReduce_eq, hstab,
    MonomialOrder.binomReduce_of_binomStep_eq_none _ (Option.isNone_iff_eq_none.1 hk)]; exact hk

private lemma sameNormalForm_of_irred_mem {d fuel : ℕ} {P G : PairL}
    (hrules : ∀ q ∈ G.map (pairToFun d),
      Finsupp.equivFunOnFinite.symm q.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin d))]
        Finsupp.equivFunOnFinite.symm q.1)
    (hG_gb : (MonomialOrder.lex : MonomialOrder (Fin d)).IsGroebnerBasis
      (MonomialOrder.binomSet ℚ (G.map (pairToFun d))) (pureBinomialIdeal ℚ (listPairSet d P)))
    {u v : List ℕ} (hu : u.length = d) (hv : v.length = d)
    (hirru : isIrred d G (listBinomReduce d fuel G u) = true)
    (hirrv : isIrred d G (listBinomReduce d fuel G v) = true)
    (hmem : monomial (listToExp d u) (1 : ℚ) - monomial (listToExp d v) 1 ∈
      pureBinomialIdeal ℚ (listPairSet d P)) : sameNormalForm d fuel G u v = true := by
  have hU : ∀ g ∈ MonomialOrder.binomSet ℚ (G.map (pairToFun d)), g ≠ 0 →
      IsUnit ((MonomialOrder.lex : MonomialOrder (Fin d)).leadingCoeff g) :=
    fun _ _ h0 ↦ MonomialOrder.lex.isUnit_leadingCoeff.2 h0
  have hr1 := (hG_gb.isRemainder_iff_eq_normalForm hU).1 <|
    MonomialOrder.isRemainder_monomial_binomReduce (R := ℚ) hrules
      (listBinomReduce_eq G u ▸ isIrred_iff.1 hirru)
  have hr2 := (hG_gb.isRemainder_iff_eq_normalForm hU).1 <|
    MonomialOrder.isRemainder_monomial_binomReduce (R := ℚ) hrules
      (listBinomReduce_eq G v ▸ isIrred_iff.1 hirrv)
  have hmon_eq : monomial (listToExp d (listBinomReduce d fuel G u)) (1 : ℚ) =
      monomial (listToExp d (listBinomReduce d fuel G v)) 1 := by
    change monomial (Finsupp.equivFunOnFinite.symm _) 1 =
      monomial (Finsupp.equivFunOnFinite.symm _) 1
    rw [listBinomReduce_eq, listBinomReduce_eq, hr1, hr2]
    exact (hG_gb.normalForm_eq_normalForm_iff hU).2 hmem
  exact decide_eq_true ((listToExp_eq_iff (listBinomReduce_length hu)
    (listBinomReduce_length hv)).1
    (AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : ℚ) ≠ 0) hmon_eq))

private lemma sameNormalForm_sound {d fuel : ℕ} {P G : PairL}
    (hG_gb : (MonomialOrder.lex : MonomialOrder (Fin d)).IsGroebnerBasis
      (MonomialOrder.binomSet ℚ (G.map (pairToFun d))) (pureBinomialIdeal ℚ (listPairSet d P)))
    {a b : List ℕ} (h : sameNormalForm d fuel G a b = true) :
    PureBinomialEquiv (listPairSet d P) (listToExp d a) (listToExp d b) := by
  have hsub : Ideal.span (MonomialOrder.binomSet ℚ [(pairToFun d (a, b))]) ≤
      Ideal.span (MonomialOrder.binomSet ℚ (G.map (pairToFun d))) :=
    MonomialOrder.span_binomSet_le_of_binomReduce (fuel := fuel) fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq
      have := congrArg (fun l (j : Fin d) ↦ l.getD j.1 0) (of_decide_eq_true h)
      rwa [listBinomReduce_eq, listBinomReduce_eq] at this
  rw [hG_gb.ideal_eq_span.symm] at hsub
  exact monomial_sub_monomial_mem_pureBinomialIdeal_iff.1
    (hsub (Ideal.subset_span ⟨pairToFun d (a, b), List.mem_singleton_self _, rfl⟩))

private lemma exists_gbCert {d : ℕ} (P : PairL)
    (hP_len : ∀ p ∈ P, p.1.length = d ∧ p.2.length = d) :
    ∃ (gCert : CertL) (F₀ : ℕ),
      (∀ p ∈ gCert.map Prod.fst, p.1.length = d ∧ p.2.length = d ∧
        listToExp d p.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin d))] listToExp d p.1) ∧
      (MonomialOrder.lex : MonomialOrder (Fin d)).IsGroebnerBasis
        (MonomialOrder.binomSet ℚ ((gCert.map Prod.fst).map (pairToFun d)))
        (pureBinomialIdeal ℚ (listPairSet d P)) ∧
      ∀ fuel ≥ F₀, checkGBCert fuel d P gCert = true := by
  let m : MonomialOrder (Fin d) := MonomialOrder.lex
  let I := pureBinomialIdeal ℚ (listPairSet d P)
  obtain ⟨Gset, hred, -⟩ := MonomialOrder.existsUnique_isReducedGroebnerBasis m I
  let Gfin : Finset (MvPolynomial (Fin d) ℚ) := hred.finite.toFinset
  have hex_pair : ∀ g ∈ Gfin.toList, ∃ e : (List ℕ × List ℕ) × List (List ℕ),
      g = MonomialOrder.binomPoly ℚ (pairToFun d e.1) ∧ e.1.1.length = d ∧ e.1.2.length = d ∧
      lexLt d e.1.2 e.1.1 = true ∧ isDerivChain d P e.1.1 e.1.2 e.2 = true := fun g hg ↦ by
    obtain ⟨b, hg_eq, hlt, heq, -⟩ := hred.exists_eq_monomial_sub_monomial_of_pureBinomialIdeal
      (by simpa [Gfin, hred.finite.mem_toFinset] using hg)
    obtain ⟨ch, hch⟩ := exists_isDerivChain heq
    refine ⟨((expToList d (m.degree g), expToList d b), ch), ?_, by simp [expToList_def],
      by simp [expToList_def], lexLt_iff.2 (by simpa [listToExp_expToList] using hlt), hch⟩
    rw [MonomialOrder.binomPoly_def]; simpa [pairToFun, expToList_def] using hg_eq
  choose f hf using hex_pair
  let gCert := Gfin.toList.attach.map fun x ↦ f x.1 x.2; let G := gCert.map Prod.fst
  have hGset : MonomialOrder.binomSet ℚ (G.map (pairToFun d)) = Gset := by
    ext g; constructor
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      obtain ⟨⟨h, hh⟩, _, rfl⟩ := List.mem_map.1 he
      rw [← (hf h hh).1]; simpa [Gfin, hred.finite.mem_toFinset] using hh
    · intro hg; have hh : g ∈ Gfin.toList := by simpa [Gfin, hred.finite.mem_toFinset] using hg
      exact ⟨pairToFun d (f g hh).1, List.mem_map_of_mem <| List.mem_map_of_mem <|
        List.mem_map.2 ⟨⟨g, hh⟩, List.mem_attach _ _, rfl⟩, (hf g hh).1⟩
  have hG_gb : m.IsGroebnerBasis (MonomialOrder.binomSet ℚ (G.map (pairToFun d))) I :=
    hGset.symm ▸ hred.isGroebnerBasis
  have hG_props : ∀ p ∈ G, p.1.length = d ∧ p.2.length = d ∧ listToExp d p.2 ≺[m] listToExp d p.1 ∧
      PureBinomialEquiv (listPairSet d P) (listToExp d p.1) (listToExp d p.2) := by
    intro p hp; obtain ⟨_, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨h, hh⟩, _, rfl⟩ := List.mem_map.1 hq
    exact ⟨(hf h hh).2.1, (hf h hh).2.2.1, lexLt_iff.1 (hf h hh).2.2.2.1,
      isDerivChain_sound (hf h hh).2.2.2.2⟩
  have hrules : ∀ q ∈ G.map (pairToFun d),
      Finsupp.equivFunOnFinite.symm q.2 ≺[m] Finsupp.equivFunOnFinite.symm q.1 := by
    rintro _ hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact (hG_props p hp).2.2.1
  have hjoin_ex (u v : List ℕ) (hu : u.length = d) (hv : v.length = d)
      (heq : PureBinomialEquiv (listPairSet d P) (listToExp d u) (listToExp d v)) :
      ∃ K, ∀ fuel ≥ K, sameNormalForm d fuel G u v = true := by
    obtain ⟨k₁, hk₁⟩ := exists_fuel_irred hrules u; obtain ⟨k₂, hk₂⟩ := exists_fuel_irred hrules v
    exact ⟨max k₁ k₂, fun fuel hf ↦ sameNormalForm_of_irred_mem hrules hG_gb hu hv
      (hk₁ fuel ((le_max_left _ _).trans hf)) (hk₂ fuel ((le_max_right _ _).trans hf))
      heq.monomial_sub_monomial_mem⟩
  obtain ⟨K₁, hK₁⟩ := exists_bound_list P fun p hp ↦ hjoin_ex p.1 p.2 (hP_len p hp).1
    (hP_len p hp).2
    (PureBinomialEquiv.of_mem (p := (listToExp d p.1, listToExp d p.2)) ⟨p, hp, rfl⟩)
  obtain ⟨K₂, hK₂⟩ := exists_bound_list (G.flatMap fun p₁ ↦ G.map fun p₂ ↦ (p₁, p₂))
    (Q := fun q fuel ↦ sameNormalForm d fuel G (sPairSide d q.1.1 q.2.1 q.1.2)
      (sPairSide d q.2.1 q.1.1 q.2.2) = true) fun q hq ↦ by
      obtain ⟨p₁, hp₁, hq'⟩ := List.mem_flatMap.1 hq; obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.1 hq'
      refine hjoin_ex _ _ (by simp [sPairSide_def]) (by simp [sPairSide_def]) ?_
      let L := listToExp d p₁.1 ⊔ listToExp d p₂.1
      have he1 : listToExp d (sPairSide d p₁.1 p₂.1 p₁.2) =
          (L - listToExp d p₁.1) + listToExp d p₁.2 := by
        ext i; simp [L, sPairSide_def, listToExp_def]
      have he2 : listToExp d (sPairSide d p₂.1 p₁.1 p₂.2) =
          (L - listToExp d p₂.1) + listToExp d p₂.2 := by
        ext i; simp [L, sPairSide_def, listToExp_def, max_comm]
      rw [he1, he2]
      have hL : (L - listToExp d p₁.1) + listToExp d p₁.1 =
          (L - listToExp d p₂.1) + listToExp d p₂.1 :=
        (tsub_add_cancel_of_le le_sup_left).trans (tsub_add_cancel_of_le le_sup_right).symm
      exact ((hG_props p₁ hp₁).2.2.2.symm.add_left _).trans
        (hL ▸ (hG_props p₂ hp₂).2.2.2.add_left _)
  refine ⟨gCert, max K₁ K₂, fun p hp ↦ ⟨(hG_props p hp).1, (hG_props p hp).2.1,
      (hG_props p hp).2.2.1⟩, hG_gb, fun fuel hfuel ↦ ?_⟩
  simp only [checkGBCert_def, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun e he ↦ ?_, hK₁ fuel ((le_max_left _ _).trans hfuel)⟩, fun p₁ hp₁ p₂ hp₂ ↦
    hK₂ fuel ((le_max_right _ _).trans hfuel) (p₁, p₂)
      (List.mem_flatMap.2 ⟨p₁, hp₁, List.mem_map.2 ⟨p₂, hp₂, rfl⟩⟩)⟩
  obtain ⟨⟨h, hh⟩, _, rfl⟩ := List.mem_map.1 he
  simp [(hf h hh).2.1, (hf h hh).2.2.1, (hf h hh).2.2.2.1, (hf h hh).2.2.2.2]

private lemma lex_finSuccEquiv_le_iff {n : ℕ} {a b : Fin (n + 1) →₀ ℕ} :
    a ≼[(MonomialOrder.lex : MonomialOrder (Fin (n + 1)))] b ↔
      a.mapDomain (_root_.finSuccEquiv n) ≼[(MonomialOrder.lex : MonomialOrder (Fin n)).optionLex]
        b.mapDomain (_root_.finSuccEquiv n) := by
  have hlt (x y : Fin (n + 1) →₀ ℕ) :
      x ≺[(MonomialOrder.lex : MonomialOrder (Fin (n + 1)))] y ↔
        x.mapDomain (_root_.finSuccEquiv n)
          ≺[(MonomialOrder.lex : MonomialOrder (Fin n)).optionLex]
          y.mapDomain (_root_.finSuccEquiv n) := by
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff, MonomialOrder.optionLex_lt_iff,
      MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]; simp only [ofLex_toLex]
    have h0 (z : Fin (n + 1) →₀ ℕ) : (z.mapDomain (_root_.finSuccEquiv n)) none = z 0 := by
      change (z.mapDomain (_root_.finSuccEquiv n)) (_root_.finSuccEquiv n 0) = z 0; simp
    have hs (z : Fin (n + 1) →₀ ℕ) (j : Fin n) :
        (z.mapDomain (_root_.finSuccEquiv n)).some j = z j.succ := by
      change (z.mapDomain (_root_.finSuccEquiv n)) (_root_.finSuccEquiv n j.succ) = z j.succ; simp
    rw [h0, h0]
    refine ⟨fun ⟨i, hi_eq, hi_lt⟩ ↦ Fin.cases (fun _ h0lt ↦ Or.inl h0lt) (fun j hj_eq hj_lt ↦
      Or.inr ⟨hj_eq 0 (Fin.succ_pos j), ⟨j, fun k hk ↦ by
        rw [hs, hs]; exact hj_eq k.succ (Fin.succ_lt_succ_iff.2 hk), by rwa [hs, hs]⟩⟩)
      i hi_eq hi_lt, ?_⟩
    rintro (h0lt | ⟨h0eq, ⟨j, hj_eq, hj_lt⟩⟩)
    · exact ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k), h0lt⟩
    · refine ⟨j.succ, fun k hk ↦ Fin.cases (fun _ ↦ h0eq) (fun k' hk' ↦ ?_) k hk,
        by rwa [hs, hs] at hj_lt⟩
      have := hj_eq k' (Fin.succ_lt_succ_iff.1 hk'); rwa [hs, hs] at this
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt,
    (MonomialOrder.lex : MonomialOrder (Fin (n + 1))).toSyn.injective.eq_iff,
    (MonomialOrder.lex : MonomialOrder (Fin n)).optionLex.toSyn.injective.eq_iff,
    (Finsupp.mapDomain_injective (_root_.finSuccEquiv n).injective).eq_iff]

private lemma colonIdeal_eq_pureBinomialIdeal {n : ℕ} (i : Fin n) (P G_i : PairL)
    (hG_props : ∀ p ∈ G_i, p.1.length = n + 1 ∧ p.2.length = n + 1 ∧
      listToExp (n + 1) p.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin (n + 1)))]
        listToExp (n + 1) p.1)
    (hG_gb : (MonomialOrder.lex : MonomialOrder (Fin (n + 1))).IsGroebnerBasis
      (MonomialOrder.binomSet ℚ (G_i.map (pairToFun (n + 1))))
      (pureBinomialIdeal ℚ (listPairSet (n + 1) (elimRules n i.1 P)))) :
    (pureBinomialIdeal ℚ (listPairSet n P)).colon {X i} =
      pureBinomialIdeal ℚ (listPairSet n (colonSlice n i.1 G_i)) := by
  let e := _root_.finSuccEquiv n
  let φ : MvPolynomial (Fin (n + 1)) ℚ ≃ₐ[ℚ] MvPolynomial (Option (Fin n)) ℚ := renameEquiv ℚ e
  let s : Set (MvPolynomial (Fin n) ℚ) :=
    (fun q : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) ↦
      monomial q.1 (1 : ℚ) - monomial q.2 1) '' listPairSet n P
  have hmap0 (v : Fin (n + 1) →₀ ℕ) : (v.mapDomain e) none = v 0 := by
    change (v.mapDomain e) (e 0) = v 0; simp
  have hmaps (v : Fin (n + 1) →₀ ℕ) (j : Fin n) : (v.mapDomain e) (some j) = v j.succ := by
    change (v.mapDomain e) (e j.succ) = v j.succ; simp
  have hsome (x : Fin n →₀ ℕ) (j : Fin n) : (x.mapDomain Option.some) (some j) = x j := by
    simp [Option.some_injective]
  have hcons (c : ℕ) (u : List ℕ) : φ (monomial (listToExp (n + 1) (c :: u)) (1 : ℚ)) =
      X none ^ c * rename Option.some (monomial (listToExp n u) 1) := by
    simp only [φ, renameEquiv_apply, rename_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
    refine congrArg (fun d ↦ monomial d (1 : ℚ)) (Finsupp.ext fun x ↦ ?_)
    rcases x with _ | j
    · rw [hmap0, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      simp [listToExp_def]
    · rw [hmaps, Finsupp.add_apply, hsome]; simp [listToExp_def]
  have hI_map : (pureBinomialIdeal ℚ (listPairSet (n + 1) (elimRules n i.1 P))).map φ.toRingHom =
      Ideal.span ((fun p ↦ X none * rename Option.some p) '' s ∪
        {(1 - X none) * rename Option.some (X i)}) := by
    rw [pureBinomialIdeal_def, Ideal.map_span]; congr 1; ext f
    simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, s, listPairSet_def,
      elimRules_def, List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨r, rfl | ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · right; change φ (monomial (listToExp (n + 1) (0 :: unitVec n i.1)) 1 -
            monomial (listToExp (n + 1) (1 :: unitVec n i.1)) 1) = _
        rw [map_sub, hcons, hcons, pow_zero, one_mul, pow_one, listToExp_unitVec, ← X]; ring
      · left; refine ⟨monomial (listToExp n p.1) 1 - monomial (listToExp n p.2) 1,
          ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
        change _ = φ (monomial (listToExp (n + 1) (1 :: p.1)) 1 -
          monomial (listToExp (n + 1) (1 :: p.2)) 1)
        rw [map_sub, map_sub, hcons, hcons, pow_one, mul_sub]
    · rintro (⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩ | rfl)
      · refine ⟨_, ⟨_, ⟨(1 :: p.1, 1 :: p.2), Or.inr ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        change φ (monomial (listToExp (n + 1) (1 :: p.1)) 1 -
          monomial (listToExp (n + 1) (1 :: p.2)) 1) = _
        rw [map_sub, map_sub, hcons, hcons, pow_one, mul_sub]
      · refine ⟨_, ⟨_, ⟨(0 :: unitVec n i.1, 1 :: unitVec n i.1), Or.inl rfl, rfl⟩, rfl⟩, ?_⟩
        change φ (monomial (listToExp (n + 1) (0 :: unitVec n i.1)) 1 -
          monomial (listToExp (n + 1) (1 :: unitVec n i.1)) 1) = _
        rw [map_sub, hcons, hcons, pow_zero, one_mul, pow_one, listToExp_unitVec, ← X]; ring
  have hG_gb' : (MonomialOrder.lex : MonomialOrder (Fin n)).optionLex.IsGroebnerBasis
      (φ '' MonomialOrder.binomSet ℚ (G_i.map (pairToFun (n + 1))))
      ((pureBinomialIdeal ℚ (listPairSet (n + 1) (elimRules n i.1 P))).map φ.toRingHom) := by
    have hlt (p : MvPolynomial (Fin (n + 1)) ℚ) :
        (MonomialOrder.lex : MonomialOrder (Fin n)).optionLex.leadingTerm (φ p) =
          φ ((MonomialOrder.lex : MonomialOrder (Fin (n + 1))).leadingTerm p) := by
      simp only [MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff, φ, renameEquiv_apply,
        rename_monomial]
      rw [MonomialOrder.degree_rename (e := e) (fun _ _ ↦ lex_finSuccEquiv_le_iff),
        coeff_rename_mapDomain e e.injective]
    rw [MonomialOrder.isGroebnerBasis_iff] at hG_gb ⊢
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact Ideal.mem_map_of_mem φ.toRingHom (hG_gb.1 hx), ?_⟩
    have himg (T : Set (MvPolynomial (Fin (n + 1)) ℚ)) :
        (MonomialOrder.lex : MonomialOrder (Fin n)).optionLex.leadingTerm '' (φ '' T) =
          φ.toRingHom '' ((MonomialOrder.lex : MonomialOrder (Fin (n + 1))).leadingTerm '' T) := by
      ext y; simp [hlt]
    have hcoe : ((pureBinomialIdeal ℚ (listPairSet (n + 1) (elimRules n i.1 P))).map
        φ.toRingHom : Set _) =
        φ '' (pureBinomialIdeal ℚ (listPairSet (n + 1) (elimRules n i.1 P)) : Set _) := by
      ext y; refine ⟨fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩,
        fun ⟨x, hx, hy⟩ ↦ hy ▸ Ideal.mem_map_of_mem φ.toRingHom hx⟩
      have hcom := Ideal.comap_map_of_bijective φ.toRingHom φ.bijective
        (I := pureBinomialIdeal ℚ (listPairSet (n + 1) (elimRules n i.1 P)))
      exact hcom ▸ Ideal.mem_comap.2 (by simpa using hy)
    rw [hcoe, himg, himg, ← Ideal.map_span φ.toRingHom, ← Ideal.map_span φ.toRingHom, hG_gb.2]
  rw [hI_map] at hG_gb'
  have hcol := hG_gb'.colon_singleton_eq_span_optionLex fun _ _ hab ↦
    mul_left_cancel₀ (X_ne_zero i) hab
  have hmul_sub (v : List ℕ) (hv0 : v.getD 0 0 = 0) (hvi : 1 ≤ v.getD (i.1 + 1) 0) :
      rename Option.some (X i * monomial (listToExp n ((List.range n).map fun j ↦
        v.getD (j + 1) 0 - if j = i.1 then 1 else 0)) (1 : ℚ)) =
      φ (monomial (listToExp (n + 1) v) 1) := by
    rw [X, monomial_mul_monomial, one_mul, rename_monomial, show φ _ = rename e _ from rfl,
      rename_monomial]
    refine congrArg (fun d ↦ monomial d (1 : ℚ)) (Finsupp.ext fun x ↦ ?_)
    rcases x with _ | j
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), hmap0]
      simpa [listToExp_def] using hv0.symm
    · rw [hsome, hmaps, Finsupp.add_apply, Finsupp.single_apply, listToExp_def, listToExp_def,
        Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        Fin.val_succ]
      have hget : ((List.range n).map fun k ↦ v.getD (k + 1) 0 - if k = i.1 then 1 else 0).getD
          j.1 0 = v.getD (j.1 + 1) 0 - if j.1 = i.1 then 1 else 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]; simp only [Fin.ext_iff, eq_comm (a := i.1)]
      split_ifs with hji <;> [rw [hji]; skip] <;> omega
  rw [pureBinomialIdeal_def, hcol, pureBinomialIdeal_def]; congr 1; ext q
  simp only [Set.mem_ofPred_eq, Set.mem_image, MonomialOrder.mem_binomSet_iff, List.mem_map,
    listPairSet_def, colonSlice_def, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hq_eq⟩
    have hne : listToExp (n + 1) p.1 ≠ listToExp (n + 1) p.2 :=
      fun h ↦ lt_irrefl _ (h ▸ (hG_props p hp).2.2)
    have hsupp (u : Fin (n + 1) →₀ ℕ)
        (hu : u ∈ (MonomialOrder.binomPoly ℚ (pairToFun (n + 1) p)).support) :
        u 0 = 0 ∧ 1 ≤ u i.succ := by
      have hmem : u.mapDomain e ∈ (rename Option.some (X i * q)).support := by
        rw [← hq_eq, mem_support_iff, show φ _ = rename e _ from rfl,
          coeff_rename_mapDomain e e.injective]; exact mem_support_iff.1 hu
      have h0 : u 0 = 0 := by
        by_contra h0; have hn0 : (u.mapDomain e) none ≠ 0 := by rwa [hmap0]
        refine mem_support_iff.1 hmem (coeff_rename_eq_zero _ _ _ fun d hd ↦ (hn0 ?_).elim)
        have := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f none) hd
        simpa [Finsupp.mapDomain_of_notMem_range] using this.symm
      refine ⟨h0, ?_⟩; by_contra hlt
      have hm0 : (u.mapDomain e) (some i) = 0 := by rw [hmaps]; omega
      rw [map_mul, rename_X, X, mem_support_iff, coeff_monomial_mul'] at hmem
      exact hmem (ite_eq_right_iff.2 fun hle ↦ by have := hle (some i); simp [hm0] at this)
    have hbp : MonomialOrder.binomPoly ℚ (pairToFun (n + 1) p) =
        monomial (listToExp (n + 1) p.1) 1 - monomial (listToExp (n + 1) p.2) 1 := rfl
    have hp1 := hsupp (listToExp (n + 1) p.1) (by
      rw [hbp, mem_support_iff, coeff_sub, coeff_monomial, coeff_monomial]; simp [hne.symm])
    have hp2 := hsupp (listToExp (n + 1) p.2) (by
      rw [hbp, mem_support_iff, coeff_sub, coeff_monomial, coeff_monomial]; simp [hne])
    refine ⟨_, ⟨_, ⟨p, ⟨hp, ⟨⟨⟨hp1.1, hp2.1⟩, hp1.2⟩, hp2.2⟩⟩, rfl⟩, rfl⟩,
      rename_injective _ (Option.some_injective _) <|
        mul_left_cancel₀ (X_ne_zero (R := ℚ) (Option.some i)) ?_⟩
    rw [← rename_X, ← map_mul, ← map_mul, ← hq_eq, hbp, mul_sub, map_sub,
      hmul_sub p.1 hp1.1 hp1.2, hmul_sub p.2 hp2.1 hp2.2, ← map_sub]
  · rintro ⟨_, ⟨_, ⟨p, ⟨hp, ⟨⟨⟨ha0, hb0⟩, ha1⟩, hb1⟩⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨pairToFun (n + 1) p, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
    rw [mul_sub, map_sub, hmul_sub p.1 ha0 ha1, hmul_sub p.2 hb0 hb1, ← map_sub]; rfl

private lemma colonSlice_lt {n : ℕ} {i : Fin n} {G_i : PairL}
    (hEi_props : ∀ p ∈ G_i, p.1.length = n + 1 ∧ p.2.length = n + 1 ∧
      listToExp (n + 1) p.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin (n + 1)))]
        listToExp (n + 1) p.1)
    {q : List ℕ × List ℕ} (hq : q ∈ colonSlice n i.1 G_i) : listToExp n q.1 ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hrG, ⟨⟨⟨h0a, h0b⟩, h1a⟩, h1b⟩⟩ := hr
  have hlt := (hEi_props r hrG).2.2; rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff] at hlt
  obtain ⟨k, hk_eq, hk_lt⟩ := hlt; intro h0
  refine Fin.cases (fun _ hlt0 ↦ ?_) (fun j _ hj_lt ↦ ?_) k hk_eq hk_lt
  · change r.2.getD 0 0 < r.1.getD 0 0 at hlt0; omega
  · have hsub0 : r.1.getD (j.1 + 1) 0 - (if j.1 = i.1 then 1 else 0) = 0 := by
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h0; simpa [listToExp_def] using this
    change r.2.getD (j.1 + 1) 0 < r.1.getD (j.1 + 1) 0 at hj_lt
    split_ifs at hsub0 with hji <;> [rw [hji] at hj_lt hsub0; skip] <;> omega

/-- **Soundness and completeness of `IsCancelWitness`**. -/
theorem isCancelMul_commPresentedSemigroup_iff_exists_witness (p : ℕ × List (List ℕ × List ℕ)) :
    IsCancelMul (commPresentedSemigroup p.1 p.2) ↔ ∃ w : ℕ, IsCancelWitness p w = true := by
  rcases p with ⟨n, rels⟩; let P := validPairsExpList n rels
  have hP_len : ∀ q ∈ P, q.1.length = n ∧ q.2.length = n := by
    intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; simp [wordCountExp_def]
  rw [isCancelMul_commPresentedSemigroup_iff, ← listPairSet_validPairsExpList n rels]
  constructor
  · intro hcancel
    obtain ⟨gCert, F₀, hG_props, hG_gb, hG_cert⟩ := exists_gbCert P hP_len
    let G := gCert.map Prod.fst
    have hrules : ∀ q ∈ G.map (pairToFun n),
        Finsupp.equivFunOnFinite.symm q.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin n))]
          Finsupp.equivFunOnFinite.symm q.1 := by
      rintro _ hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact (hG_props r hr).2.2
    have hjoin (u v : List ℕ) (hu : u.length = n) (hv : v.length = n)
        (hmem : monomial (listToExp n u) (1 : ℚ) - monomial (listToExp n v) 1 ∈
          pureBinomialIdeal ℚ (listPairSet n P)) :
        ∃ K, ∀ fuel ≥ K, sameNormalForm n fuel G u v = true := by
      obtain ⟨k₁, hk₁⟩ := exists_fuel_irred hrules u; obtain ⟨k₂, hk₂⟩ := exists_fuel_irred hrules v
      exact ⟨max k₁ k₂, fun fuel hf ↦ sameNormalForm_of_irred_mem hrules hG_gb hu hv
        (hk₁ fuel ((le_max_left _ _).trans hf)) (hk₂ fuel ((le_max_right _ _).trans hf)) hmem⟩
    have helim_ex : ∀ i : Fin n, ∃ ec F_i, ∀ fuel ≥ F_i,
        checkGBCert fuel (n + 1) (elimRules n i.1 P) ec = true ∧
          checkColonSlice fuel n G (colonSlice n i.1 (ec.map Prod.fst)) = true := fun i ↦ by
      have hE_len : ∀ r ∈ elimRules n i.1 P, r.1.length = n + 1 ∧ r.2.length = n + 1 := by
        intro r hr; rcases List.mem_cons.1 hr with rfl | hr; · simp [unitVec_def]
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr; simp [(hP_len q hq).1, (hP_len q hq).2]
      obtain ⟨ec, F1, hEi_props, hEi_gb, hEi_cert⟩ := exists_gbCert (elimRules n i.1 P) hE_len
      let C := colonSlice n i.1 (ec.map Prod.fst)
      have hcol_eq := colonIdeal_eq_pureBinomialIdeal i P (ec.map Prod.fst) hEi_props hEi_gb
      have hC_len : ∀ q ∈ C, q.1.length = n ∧ q.2.length = n := by
        intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; simp
      have hC_mem (q : List ℕ × List ℕ) (hq : q ∈ C) :
          monomial (Finsupp.single i 1 + listToExp n q.1) (1 : ℚ) -
            monomial (Finsupp.single i 1 + listToExp n q.2) 1 ∈
            pureBinomialIdeal ℚ (listPairSet n P) := by
        have hm : monomial (listToExp n q.1) (1 : ℚ) - monomial (listToExp n q.2) 1 ∈
            (pureBinomialIdeal ℚ (listPairSet n P)).colon {X i} :=
          hcol_eq ▸ Ideal.subset_span ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        simpa [X, smul_eq_mul, sub_mul, monomial_mul_monomial, mul_one,
          add_comm _ (Finsupp.single i 1)] using Submodule.mem_colon_singleton.1 hm
      obtain ⟨F2, hF2⟩ := exists_bound_list C (Q := fun q fuel ↦
          (if isNonZeroVec n q.2 then sameNormalForm n fuel G q.1 q.2
           else (List.range n).all fun j ↦
             sameNormalForm n fuel G (listAdd n q.1 (unitVec n j)) (unitVec n j)) = true)
          fun q hq ↦ by
        have hq1_nz := colonSlice_lt hEi_props hq
        by_cases hq2 : isNonZeroVec n q.2 = true
        · simp only [hq2, ↓reduceIte]
          exact hjoin q.1 q.2 (hC_len q hq).1 (hC_len q hq).2
            (hcancel i _ _ hq1_nz (isNonZeroVec_iff.1 hq2) (hC_mem q hq))
        · have hq2_z : listToExp n q.2 = 0 := by by_contra h; exact hq2 (isNonZeroVec_iff.2 h)
          simp only [hq2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Kj, hKj⟩ := exists_bound_list (List.finRange n) (Q := fun j fuel ↦
              sameNormalForm n fuel G (listAdd n q.1 (unitVec n j.1)) (unitVec n j.1) = true)
              fun j _ ↦ by
            have hm := Ideal.mul_mem_left _ (monomial (Finsupp.single j 1) (1 : ℚ)) (hC_mem q hq)
            have hmul : monomial (Finsupp.single i 1 + (listToExp n q.1 + Finsupp.single j 1))
                  (1 : ℚ) - monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 ∈
                pureBinomialIdeal ℚ (listPairSet n P) := by
              simpa [hq2_z, mul_sub, monomial_mul_monomial, mul_one, add_assoc, add_comm,
                add_left_comm] using hm
            refine hjoin _ _ (by simp [listAdd_def]) (by simp [unitVec_def]) ?_
            rw [listToExp_listAdd, listToExp_unitVec]
            exact hcancel i _ _ (by simp) (Finsupp.single_ne_zero.2 one_ne_zero) hmul
          exact ⟨Kj, fun fuel hf ↦ List.all_eq_true.2 fun j hj ↦
            hKj fuel hf ⟨j, List.mem_range.1 hj⟩ (List.mem_finRange _)⟩
      exact ⟨ec, max F1 F2, fun fuel hf ↦ ⟨hEi_cert fuel ((le_max_left _ _).trans hf),
        List.all_eq_true.2 (hF2 fuel ((le_max_right _ _).trans hf))⟩⟩
    choose ec Fi hFi using helim_ex
    obtain ⟨F_all, hF_all⟩ := exists_bound_list (List.finRange n) fun i _ ↦ ⟨Fi i, hFi i⟩
    let fuel := max F₀ F_all; let elimCerts := (List.finRange n).map ec
    refine ⟨Encodable.encode (α := CancelWitnessCode) (fuel, gCert, elimCerts), ?_⟩
    simp only [isCancelWitness_def, Encodable.encodek, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range]
    refine ⟨⟨hG_cert fuel (le_max_left _ _), by simp [elimCerts]⟩, fun i hi ↦ ?_⟩
    have hget : elimCerts.getD i [] = ec ⟨i, hi⟩ := by
      simp [elimCerts, List.getD_eq_getElem?_getD, hi]
    rw [hget]; exact hF_all fuel (le_max_right _ _) ⟨i, hi⟩ (List.mem_finRange _)
  · rintro ⟨w, hw⟩; rw [isCancelWitness_def] at hw
    cases hdec : Encodable.decode (α := CancelWitnessCode) w with
    | none => rw [hdec] at hw; cases hw
    | some data =>
      rcases data with ⟨fuel, gCert, elimCerts⟩; rw [hdec] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hw
      obtain ⟨⟨hG_cert, _⟩, hall⟩ := hw; obtain ⟨_, hG_gb⟩ := checkGBCert_sound hG_cert
      intro i u v hu hv hmem; obtain ⟨hEi_cert, hC_ok⟩ := hall i.1 i.2
      let ec := elimCerts.getD i.1 []; obtain ⟨hEi_props, hEi_gb⟩ := checkGBCert_sound hEi_cert
      let C := colonSlice n i.1 (ec.map Prod.fst)
      have hcol_eq := colonIdeal_eq_pureBinomialIdeal i P (ec.map Prod.fst) hEi_props hEi_gb
      have hC_equiv : PureBinomialEquiv (listPairSet n C) u v :=
        monomial_sub_monomial_mem_pureBinomialIdeal_iff.1 <| by
          rw [← hcol_eq, Submodule.mem_colon_singleton]
          simpa [X, smul_eq_mul, sub_mul, monomial_mul_monomial, mul_one,
            add_comm _ (Finsupp.single i 1)] using hmem
      rw [checkColonSlice_def, List.all_eq_true] at hC_ok
      have hq_act {q : List ℕ × List ℕ} (hqC : q ∈ C) (hq2 : isNonZeroVec n q.2 = false)
          {x : Fin n →₀ ℕ} (hx : x ≠ 0) :
          PureBinomialEquiv (listPairSet n P) (x + listToExp n q.1) x := by
        have hok := hC_ok q hqC
        simp only [hq2, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hok
        obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ 0 := by
          by_contra h; push Not at h; exact hx (Finsupp.ext h)
        have hje := sameNormalForm_sound hG_gb (hok j.1 j.2)
        rw [listToExp_listAdd, listToExp_unitVec] at hje
        have hx_eq : (x - Finsupp.single j 1) + (listToExp n q.1 + Finsupp.single j 1) =
            x + listToExp n q.1 ∧ (x - Finsupp.single j 1) + Finsupp.single j 1 = x := by
          constructor <;> (ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_apply]; split_ifs with hkj <;> [subst hkj; skip] <;> omega)
        rw [← hx_eq.1]; conv_rhs => rw [← hx_eq.2]
        exact hje.add_left (x - Finsupp.single j 1)
      classical
      let e₀ : Fin n →₀ ℕ :=
        if h : ∃ q₀ ∈ C, isNonZeroVec n q₀.2 = false then listToExp n h.choose.1 else 0
      let φ : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun x ↦ if x = 0 then e₀ else x
      have hstep (a b : Fin n →₀ ℕ) (hs : PureBinomialStep (listPairSet n C) a b) :
          PureBinomialEquiv (listPairSet n P) (φ a) (φ b) := by
        obtain ⟨t, _, ⟨q, hqC, rfl⟩, hdir⟩ := hs; have hq1_nz := colonSlice_lt hEi_props hqC
        suffices h0 : PureBinomialEquiv (listPairSet n P) (φ (t + listToExp n q.1))
            (φ (t + listToExp n q.2)) by
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h0, h0.symm]
        cases hq2 : isNonZeroVec n q.2 with
        | true =>
          have hqok := hC_ok q hqC; simp only [hq2, ↓reduceIte] at hqok
          simp only [φ, add_eq_zero, hq1_nz, isNonZeroVec_iff.1 hq2, and_false, ↓reduceIte]
          exact (sameNormalForm_sound hG_gb hqok).add_left t
        | false =>
          have hex : ∃ q₀ ∈ C, isNonZeroVec n q₀.2 = false := ⟨q, hqC, hq2⟩
          have hq2_z : listToExp n q.2 = 0 := by
            by_contra h; exact Bool.false_ne_true (hq2.symm.trans (isNonZeroVec_iff.2 h))
          rcases eq_or_ne t 0 with rfl | ht
          · simp only [φ, e₀, hex, ↓reduceDIte, zero_add, hq1_nz, hq2_z, ↓reduceIte]
            obtain ⟨hq₀C, hq₀2⟩ := hex.choose_spec
            exact ((hq_act hq₀C hq₀2 hq1_nz).symm.trans
              (add_comm (listToExp n q.1) _ ▸ hq_act hqC hq2 (colonSlice_lt hEi_props hq₀C)))
          · simp only [φ, add_eq_zero, hq1_nz, and_false, ht, hq2_z, add_zero, ↓reduceIte]
            exact hq_act hqC hq2 ht
      have hlift : ∀ a b, PureBinomialEquiv (listPairSet n C) a b →
          PureBinomialEquiv (listPairSet n P) (φ a) (φ b) := fun a b hab ↦ by
        induction hab with
        | refl => exact PureBinomialEquiv.refl _ _
        | tail _ hs ih => exact ih.trans (hstep _ _ hs)
      rw [monomial_sub_monomial_mem_pureBinomialIdeal_iff]
      simpa [φ, hu, hv] using hlift u v hC_equiv

/-- **Soundness and completeness of `NotCancelWitness`**. -/
theorem not_isCancelMul_commPresentedSemigroup_iff_exists_witness
    (p : ℕ × List (List ℕ × List ℕ)) :
    ¬ IsCancelMul (commPresentedSemigroup p.1 p.2) ↔ ∃ w : ℕ, NotCancelWitness p w = true := by
  rcases p with ⟨n, rels⟩; let P := validPairsExpList n rels
  have hP_len : ∀ q ∈ P, q.1.length = n ∧ q.2.length = n := by
    intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; simp [wordCountExp_def]
  rw [isCancelMul_commPresentedSemigroup_iff, ← listPairSet_validPairsExpList n rels]; push Not
  constructor
  · rintro ⟨i, u, v, hu, hv, hmem, hnot⟩
    obtain ⟨gCert, F₀, hG_props, hG_gb, hG_cert⟩ := exists_gbCert P hP_len
    let G := gCert.map Prod.fst
    have hrules : ∀ q ∈ G.map (pairToFun n),
        Finsupp.equivFunOnFinite.symm q.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin n))]
          Finsupp.equivFunOnFinite.symm q.1 := by
      rintro _ hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact (hG_props r hr).2.2
    let α := expToList n u; let β := expToList n v
    obtain ⟨eqChain, hch⟩ := exists_isDerivChain
      (monomial_sub_monomial_mem_pureBinomialIdeal_iff.1 hmem)
    obtain ⟨k₁, hk₁⟩ := exists_fuel_irred hrules α; obtain ⟨k₂, hk₂⟩ := exists_fuel_irred hrules β
    let fuel := max F₀ (max k₁ k₂)
    have hadd (w : Fin n →₀ ℕ) :
        listAdd n (unitVec n i.1) (expToList n w) = expToList n (Finsupp.single i 1 + w) := by
      rw [← expToList_listToExp (show (listAdd n _ _).length = n by simp [listAdd_def]),
        listToExp_listAdd, listToExp_unitVec, listToExp_expToList]
    have hne_nf : sameNormalForm n fuel G α β = false :=
      Bool.eq_false_iff.2 fun hsnf ↦ hnot <| by
        have heq := sameNormalForm_sound hG_gb hsnf
        rw [listToExp_expToList, listToExp_expToList] at heq; exact heq.monomial_sub_monomial_mem
    refine ⟨Encodable.encode (α := NotCancelWitnessCode) (fuel, gCert, i.1, α, β, eqChain), ?_⟩
    simp only [notCancelWitness_def, Encodable.encodek, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨i.2, by simp [α, expToList_def]⟩, by simp [β, expToList_def]⟩,
      isNonZeroVec_iff.2 (by rwa [listToExp_expToList])⟩,
      isNonZeroVec_iff.2 (by rwa [listToExp_expToList])⟩,
      hG_cert fuel (le_max_left _ _)⟩, by rwa [hadd u, hadd v]⟩,
      hk₁ fuel ((le_max_left _ _).trans (le_max_right _ _))⟩,
      hk₂ fuel ((le_max_right _ _).trans (le_max_right _ _))⟩, hne_nf⟩
  · rintro ⟨w, hw⟩; rw [notCancelWitness_def] at hw
    cases hdec : Encodable.decode (α := NotCancelWitnessCode) w with
    | none => rw [hdec] at hw; cases hw
    | some data =>
      rcases data with ⟨fuel, gCert, i, α, β, eqChain⟩; rw [hdec] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hαl⟩, hβl⟩, hαz⟩, hβz⟩, hG_cert⟩, hch⟩, hirrα⟩, hirrβ⟩, hne⟩ := hw
      obtain ⟨hG_props, hG_gb⟩ := checkGBCert_sound hG_cert
      have hrules : ∀ q ∈ (gCert.map Prod.fst).map (pairToFun n),
          Finsupp.equivFunOnFinite.symm q.2 ≺[(MonomialOrder.lex : MonomialOrder (Fin n))]
            Finsupp.equivFunOnFinite.symm q.1 := by
        rintro _ hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact (hG_props r hr).2.2
      refine ⟨⟨i, hi⟩, listToExp n α, listToExp n β, isNonZeroVec_iff.1 hαz, isNonZeroVec_iff.1 hβz,
        ?_, fun hmem ↦ absurd (sameNormalForm_of_irred_mem hrules hG_gb hαl hβl hirrα hirrβ hmem)
          (by simp [hne])⟩
      have heq := isDerivChain_sound hch
      rw [listToExp_listAdd, listToExp_listAdd, listToExp_unitVec ⟨i, hi⟩] at heq
      exact heq.monomial_sub_monomial_mem

/-- **Constructive decidability of cancellativity for finitely presented commutative semigroups**
(Narendran & Ó'Dúnlaing 1989, Theorem 5.8; cited in `main.tex`, `thm:no`). -/
theorem computablePred_isCancelMul_commPresentedSemigroup :
    ComputablePred fun p : ℕ × List (List ℕ × List ℕ) ↦
      IsCancelMul (commPresentedSemigroup p.1 p.2) := by
  rw [ComputablePred.computable_iff_re_compl_re']; refine ⟨?_, ?_⟩
  · have h : REPred fun p : ℕ × List (List ℕ × List ℕ) ↦ ∃ w : ℕ, IsCancelWitness p w = true :=
      ComputablePred.rePred_exists
        (PrimrecPred.computablePred (Primrec.eq.comp primrec_isCancelWitness (Primrec.const true)))
    exact h.of_eq fun p ↦ (isCancelMul_commPresentedSemigroup_iff_exists_witness p).symm
  · have h : REPred fun p : ℕ × List (List ℕ × List ℕ) ↦ ∃ w : ℕ, NotCancelWitness p w = true :=
      ComputablePred.rePred_exists
        (PrimrecPred.computablePred (Primrec.eq.comp primrec_notCancelWitness (Primrec.const true)))
    exact h.of_eq fun p ↦ (not_isCancelMul_commPresentedSemigroup_iff_exists_witness p).symm

end Papers.arxiv_2410_11292
