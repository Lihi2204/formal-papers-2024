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

public import Papers.arxiv_2410_11292.ExchangeableDecidable
public import Papers.arxiv_2410_11292.SeparableDecidable
public import Papers.arxiv_2410_11292.Semigroup
public import Papers.arxiv_2410_11292.BinomialBuchberger
public import Papers.arxiv_2410_11292.TorsionFreeDecidable
import TauCeti.Computability.RE

/-!
# Decidability of Irreducible Quantification (`thm:decidable`)

Complete proof of the main theorem (`thm:decidable-intro`, `main.tex:204-206`, and
`thm:decidable`, `main.tex:638-664`) of Hidetada Wachi, *Decision problem on interactions*
(`arXiv:2410.11292v1`):

1. Decide exchangeability (`computablePred_isExchangeable`, `prop:exchangeable-is-decidable`) and
   separability (`computablePred_isSeparable`, `lem:separable-decide`).
2. When exchangeable, identify `interactionSemigroup (ofArcList n L)` with the finitely presented
   commutative semigroup `commPresentedSemigroup n (arcListToWordRels n L)` and decide
   cancellativity via pure-binomial Buchberger / colon-ideal certificates
   (`computablePred_isCancelMul_commPresentedSemigroup`, Narendran & Ó'Dúnlaing 1989, Theorem 5.8).
3. When exchangeable and cancellative, decide power-cancellativity via torsion-freeness of the
   Grothendieck quotient `(Fin n → ℤ) ⧸ interactionRelSubgroup (ofArcList n L)` using rectangular
   integer Smith normal form (`computablePred_envelopingGroup_torsionFree`, Grillet [CS, II,
   Proposition 5.4]).
4. Combine with `swapArcs` (`(ofArcList n L).swapClosure = ofArcList n (swapArcs L)`) and
   `Interaction.isIrreduciblyQuantified_swapClosure_iff` so that `thm:decidable` holds
   **unconditionally** for every interaction `(ofArcList n L)`, without requiring an external
   site-swap symmetry assumption.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Computability

/-! ### 1. Primitive-Recursive Helpers and Pullback of `ComputablePred` -/

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {q : β → Prop} (hq : ComputablePred q) {f : α → β} (hf : Computable f) :
    ComputablePred fun a ↦ q (f a) := by
  obtain ⟨_, hq'⟩ := hq
  classical
  exact Computable.computablePred <| (hq'.comp hf).of_eq fun _ ↦ by simp

private lemma primrec_list_filter_local {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a ↦ (f a).filter fun b ↦ p (a, b) := by
  have hstep : Primrec₂ fun (a : α) (q : β × List β) ↦
      if p (a, q.1) = true then q.1 :: q.2 else q.2 :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp (hp.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
        (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const ([] : List β)) hstep).of_eq fun a ↦ ?_
  clear hstep hf hp
  induction (f a) with
  | nil => rfl
  | cons b bs ih => simp only [List.foldr_cons, List.filter_cons, ih]

/-! ### 2. Bridging `interactionSemigroup` and `commPresentedSemigroup` -/

/-- Validated non-loop two-letter word relations extracted from an arc list `L` on `Fin n`. -/
def arcListToWordRels (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : List (List ℕ × List ℕ) :=
  (L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n && (e.1 != e.2)).map
    fun e ↦ ([e.1.1, e.1.2], [e.2.1, e.2.2])

/-- Definitional unfolding of `arcListToWordRels`. -/
lemma arcListToWordRels_def (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    arcListToWordRels n L =
      (L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n && (e.1 != e.2)).map
        fun e ↦ ([e.1.1, e.1.2], [e.2.1, e.2.2]) :=
  rfl

private lemma primrec_arcListToWordRels :
    Primrec fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦ (p.1, arcListToWordRels p.1 p.2) := by
  let P := ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))
  let E := (ℕ × ℕ) × (ℕ × ℕ)
  have hpred : Primrec fun q : P × E ↦
      decide (q.2.1.1 < q.1.1) && decide (q.2.1.2 < q.1.1) &&
      decide (q.2.2.1 < q.1.1) && decide (q.2.2.2 < q.1.1) && (q.2.1 != q.2.2) := by
    have hq11 : Primrec fun q : P × E ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    have hq2 : Primrec fun q : P × E ↦ q.2 := Primrec.snd
    have hlt1 := (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp hq2)) hq11).decide
    have hlt2 := (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.fst.comp hq2)) hq11).decide
    have hlt3 := (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp hq2)) hq11).decide
    have hlt4 := (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp hq2)) hq11).decide
    have hne : Primrec fun q : P × E ↦ q.2.1 != q.2.2 :=
      Primrec.not.comp ((Primrec.beq (α := ℕ × ℕ)).comp
        (Primrec.fst.comp hq2) (Primrec.snd.comp hq2))
    exact Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hlt1 hlt2) hlt3) hlt4) hne
  have hfilt : Primrec fun p : P ↦
      p.2.filter fun e ↦ e.1.1 < p.1 && e.1.2 < p.1 && e.2.1 < p.1 && e.2.2 < p.1 && (e.1 != e.2) :=
    (primrec_list_filter_local Primrec.snd hpred).of_eq fun _ ↦ rfl
  have hpair : Primrec₂ fun (_ : P) (e : E) ↦ ([e.1.1, e.1.2], [e.2.1, e.2.2]) := by
    have hw1 : Primrec fun q : P × E ↦ [q.2.1.1, q.2.1.2] :=
      Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const ([] : List ℕ)))
    have hw2 : Primrec fun q : P × E ↦ [q.2.2.1, q.2.2.2] :=
      Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const ([] : List ℕ)))
    exact Primrec₂.mk (Primrec.pair hw1 hw2)
  have hmap : Primrec fun p : P ↦ arcListToWordRels p.1 p.2 :=
    (Primrec.list_map
      (f := fun p : P ↦
        p.2.filter fun e ↦
          e.1.1 < p.1 && e.1.2 < p.1 && e.2.1 < p.1 && e.2.2 < p.1 && (e.1 != e.2))
      (g := fun (_ : P) (e : E) ↦ ([e.1.1, e.1.2], [e.2.1, e.2.2]))
      hfilt hpair).of_eq fun _ ↦ rfl
  exact Primrec.pair Primrec.fst hmap

private lemma word_eq_of_map_val_two {n : ℕ} {w : FreeSemigroup (Fin n)} {a b : ℕ}
    (hw : w.toList.map Fin.val = [a, b]) :
    ∃ (ha : a < n) (hb : b < n),
      w = FreeSemigroup.of ⟨a, ha⟩ * FreeSemigroup.of ⟨b, hb⟩ := by
  rcases hlist : w.toList with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · simp [hlist] at hw
  · simp [hlist] at hw
  · simp only [hlist, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
    rcases hw with ⟨rfl, rfl⟩
    refine ⟨x.2, y.2, FreeSemigroup.toList_injective ?_⟩
    simp [hlist, FreeSemigroup.toList_mul, FreeSemigroup.toList_of]
  · simp [hlist] at hw

/-- When `(ofArcList n L)` is exchangeable, `interactionSemigroup (ofArcList n L)` is canonically
isomorphic to `commPresentedSemigroup n (arcListToWordRels n L)`. -/
noncomputable def interactionSemigroupMulEquivCommPresented {n : ℕ}
    {L : List ((ℕ × ℕ) × (ℕ × ℕ))} (hexch : (ofArcList n L).IsExchangeable) :
    interactionSemigroup (ofArcList n L) ≃*
      commPresentedSemigroup n (arcListToWordRels n L) := by
  let R₁ := interactionRels (ofArcList n L)
  let R₂ := SemigroupPresentation.commRels (Fin n) ∪ validWordRels n (arcListToWordRels n L)
  have hcomm := (commutative_interactionSemigroup_iff (ofArcList n L)).mpr hexch
  have hmk₁ : FreeSemigroup.lift (PresentedSemigroup.of R₁) = PresentedSemigroup.mk R₁ :=
    FreeSemigroup.hom_ext (funext fun _ ↦ rfl)
  have hmk₂ : FreeSemigroup.lift (PresentedSemigroup.of R₂) = PresentedSemigroup.mk R₂ :=
    FreeSemigroup.hom_ext (funext fun _ ↦ rfl)
  let fwd : interactionSemigroup (ofArcList n L) →ₙ*
      commPresentedSemigroup n (arcListToWordRels n L) :=
    PresentedSemigroup.lift (PresentedSemigroup.of R₂) fun u v huv ↦ by
      rw [hmk₂]
      obtain ⟨i, j, k, l, hadj, hEq⟩ := mem_interactionRels_iff.mp huv
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [ofArcList_adj] at hadj
      have hne_val : (i.1, j.1) ≠ (k.1, l.1) := fun h ↦
        hadj.1 (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
      rcases hadj.2 with hmem | hmem
      · refine PresentedSemigroup.mk_eq_mk_of_mem (Or.inr ?_)
        rw [mem_validWordRels_iff, arcListToWordRels_def]
        simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
          List.nil_append, List.map_cons, List.map_nil, List.mem_map, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨((i.1, j.1), (k.1, l.1)), ⟨hmem, ⟨⟨⟨i.2, j.2⟩, k.2⟩, l.2⟩, hne_val⟩, rfl⟩
      · refine (PresentedSemigroup.mk_eq_mk_of_mem (Or.inr ?_)).symm
        rw [mem_validWordRels_iff, arcListToWordRels_def]
        simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
          List.nil_append, List.map_cons, List.map_nil, List.mem_map, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨((k.1, l.1), (i.1, j.1)), ⟨hmem, ⟨⟨⟨k.2, l.2⟩, i.2⟩, j.2⟩, hne_val.symm⟩, rfl⟩
  let bwd : commPresentedSemigroup n (arcListToWordRels n L) →ₙ*
      interactionSemigroup (ofArcList n L) :=
    PresentedSemigroup.lift (PresentedSemigroup.of R₁) fun u v huv ↦ by
      rw [hmk₁]
      rcases huv with hcr | hwr
      · obtain ⟨a, b, hEq⟩ := SemigroupPresentation.mem_commRels_iff.mp hcr
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp only [map_mul, PresentedSemigroup.mk_of]
        exact hcomm _ _
      · rw [mem_validWordRels_iff, arcListToWordRels_def] at hwr
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          bne_iff_ne, Prod.mk.injEq] at hwr
        obtain ⟨e, ⟨heL, _, hne⟩, hu, hv⟩ := hwr
        obtain ⟨ha, hb, rfl⟩ := word_eq_of_map_val_two hu.symm
        obtain ⟨hc, hd, rfl⟩ := word_eq_of_map_val_two hv.symm
        refine PresentedSemigroup.mk_eq_mk_of_mem (mem_interactionRels_iff.mpr ?_)
        refine ⟨⟨e.1.1, ha⟩, ⟨e.1.2, hb⟩, ⟨e.2.1, hc⟩, ⟨e.2.2, hd⟩, ?_, rfl⟩
        rw [ofArcList_adj]
        refine ⟨fun heq ↦ hne ?_, Or.inl heL⟩
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
  exact MulHom.toMulEquiv fwd bwd
    (PresentedSemigroup.ext fun i ↦ by
      change bwd (fwd (PresentedSemigroup.of R₁ i)) = PresentedSemigroup.of R₁ i
      rw [PresentedSemigroup.lift_of, PresentedSemigroup.lift_of])
    (PresentedSemigroup.ext fun i ↦ by
      change fwd (bwd (PresentedSemigroup.of R₂ i)) = PresentedSemigroup.of R₂ i
      rw [PresentedSemigroup.lift_of, PresentedSemigroup.lift_of])

private lemma isCancelMul_of_mulEquiv {M N : Type*} [Semigroup M] [Semigroup N] (e : M ≃* N) :
    IsCancelMul M ↔ IsCancelMul N := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let _ := h
    exact
      { mul_left_cancel := fun a b c habc ↦ e.symm.injective <|
          mul_left_cancel (a := e.symm a) (by simpa only [← map_mul] using congrArg e.symm habc)
        mul_right_cancel := fun a b c habc ↦ e.symm.injective <|
          mul_right_cancel (b := e.symm a) (by simpa only [← map_mul] using congrArg e.symm habc) }
  · let _ := h
    exact
      { mul_left_cancel := fun a b c habc ↦ e.injective <|
          mul_left_cancel (a := e a) (by simpa only [← map_mul] using congrArg e habc)
        mul_right_cancel := fun a b c habc ↦ e.injective <|
          mul_right_cancel (b := e a) (by simpa only [← map_mul] using congrArg e habc) }

/-- Under exchangeability, `interactionSemigroup (ofArcList n L)` is cancellative if and only if
`commPresentedSemigroup n (arcListToWordRels n L)` is cancellative (`main.tex:650-651`). -/
theorem isCancelMul_interactionSemigroup_iff_commPresented {n : ℕ}
    {L : List ((ℕ × ℕ) × (ℕ × ℕ))} (hexch : (ofArcList n L).IsExchangeable) :
    IsCancelMul (interactionSemigroup (ofArcList n L)) ↔
      IsCancelMul (commPresentedSemigroup n (arcListToWordRels n L)) :=
  isCancelMul_of_mulEquiv (interactionSemigroupMulEquivCommPresented hexch)

/-- Joint computability of exchangeability and cancellativity of `interactionSemigroup`
(`main.tex:645, 650-651`). -/
theorem computablePred_isExchangeable_and_isCancelMul :
    ComputablePred fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      (ofArcList p.1 p.2).IsExchangeable ∧
        IsCancelMul (interactionSemigroup (ofArcList p.1 p.2)) := by
  have hc := computablePred_comp computablePred_isCancelMul_commPresentedSemigroup
    primrec_arcListToWordRels.to_comp
  refine (computablePred_isExchangeable.and hc).of_eq fun p ↦ ?_
  exact ⟨fun ⟨he, hcm⟩ ↦ ⟨he, (isCancelMul_interactionSemigroup_iff_commPresented he).mpr hcm⟩,
    fun ⟨he, hcm⟩ ↦ ⟨he, (isCancelMul_interactionSemigroup_iff_commPresented he).mp hcm⟩⟩

/-! ### 3. Swap-Symmetric Characterization and Unconditional `thm:decidable` -/

/-- Full semigroup characterization of irreducible quantification for site-swap symmetric
interactions (`main.tex:645-658`). -/
theorem isIrreduciblyQuantified_iff_of_isSwapSymmetric {n : ℕ} {I : Interaction (Fin n)}
    (hswap : I.IsSwapSymmetric) :
    I.IsIrreduciblyQuantified ↔
      I.IsSeparable ∧ I.IsExchangeable ∧
        IsCancelMul (interactionSemigroup I) ∧ IsPowerCancellative (interactionSemigroup I) := by
  refine ⟨fun hirr ↦ ?_, fun ⟨hsep, hexch, hcan, hpc⟩ ↦
    (isIrreduciblyQuantified_iff_cancel_and_powerCancel hsep hexch).mpr ⟨hcan, hpc⟩⟩
  have hsep : I.IsSeparable := Interaction.IsIrreduciblyQuantified.isSeparable I hirr
  have hexch : I.IsExchangeable :=
    Interaction.IsIrreduciblyQuantified.isExchangeable_of_isSwapSymmetric I hirr hswap
  obtain ⟨hcan, hpc⟩ := (isIrreduciblyQuantified_iff_cancel_and_powerCancel hsep hexch).mp hirr
  exact ⟨hsep, hexch, hcan, hpc⟩

/-- Computability of the four-part semigroup criterion
`IsSeparable ∧ IsExchangeable ∧ IsCancelMul ∧ IsPowerCancellative` (`main.tex:645-663`). -/
theorem computablePred_separable_exchangeable_cancel_powerCancel :
    ComputablePred fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      (ofArcList p.1 p.2).IsSeparable ∧
        (ofArcList p.1 p.2).IsExchangeable ∧
        IsCancelMul (interactionSemigroup (ofArcList p.1 p.2)) ∧
        IsPowerCancellative (interactionSemigroup (ofArcList p.1 p.2)) := by
  have hexch_can_pc : ComputablePred fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      (ofArcList p.1 p.2).IsExchangeable ∧
        IsCancelMul (interactionSemigroup (ofArcList p.1 p.2)) ∧
        IsPowerCancellative (interactionSemigroup (ofArcList p.1 p.2)) := by
    refine (computablePred_isExchangeable_and_isCancelMul.and
        computablePred_envelopingGroup_torsionFree).of_eq fun p ↦ ?_
    exact ⟨fun ⟨⟨he, hc⟩, htf⟩ ↦ ⟨he, hc,
        (isPowerCancellative_ofArcList_iff_quotient_torsionFree p.1 p.2 he hc).mpr htf⟩,
      fun ⟨he, hc, hpc⟩ ↦ ⟨⟨he, hc⟩,
        (isPowerCancellative_ofArcList_iff_quotient_torsionFree p.1 p.2 he hc).mp hpc⟩⟩
  exact computablePred_isSeparable.and hexch_can_pc

/-- Append the site-swapped partner `((t, s), (t', s'))` of every arc in `L`. -/
def swapArcs (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  L ++ L.map fun e ↦ ((e.1.2, e.1.1), (e.2.2, e.2.1))

/-- Definitional unfolding of `swapArcs`. -/
lemma swapArcs_def (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    swapArcs L = L ++ L.map fun e ↦ ((e.1.2, e.1.1), (e.2.2, e.2.1)) :=
  rfl

/-- `ofArcList n (swapArcs L)` realizes `(ofArcList n L).swapClosure`. -/
@[simp]
theorem ofArcList_swapArcs (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    ofArcList n (swapArcs L) = (ofArcList n L).swapClosure := by
  ext ⟨u1, u2⟩ ⟨v1, v2⟩
  simp only [ofArcList_adj, Interaction.swapClosure_adj, Prod.swap_prod_mk, swapArcs_def,
    List.mem_append, List.mem_map]
  have hneq : ((u2, u1) ≠ (v2, v1)) ↔ ((u1, u2) ≠ (v1, v2)) := by
    simp only [ne_eq, Prod.mk.injEq, and_comm]
  have hmap (a b c d : ℕ) :
      (∃ e ∈ L, ((e.1.2, e.1.1), (e.2.2, e.2.1)) = ((a, b), (c, d))) ↔
        ((b, a), (d, c)) ∈ L := by
    refine ⟨fun ⟨⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩, he, hEq⟩ ↦ ?_, fun h ↦ ⟨((b, a), (d, c)), h, rfl⟩⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact he
  rw [hmap, hmap, hneq]
  tauto

private lemma primrec_swapArcs :
    Primrec fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦ (p.1, swapArcs p.2) := by
  let P := ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))
  let E := (ℕ × ℕ) × (ℕ × ℕ)
  have hsw : Primrec₂ fun (_ : P) (e : E) ↦ ((e.1.2, e.1.1), (e.2.2, e.2.1)) :=
    Primrec₂.mk <| Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hmap := Primrec.list_map (f := fun p : P ↦ p.2)
    (g := fun (_ : P) (e : E) ↦ ((e.1.2, e.1.1), (e.2.2, e.2.1))) Primrec.snd hsw
  exact Primrec.pair Primrec.fst
    ((Primrec.list_append.comp Primrec.snd hmap).of_eq fun _ ↦ rfl)

/-- **Main Theorem (`thm:decidable` / `thm:decidable-intro`, `main.tex:204-206, 638-664`)**:
Testing whether an arbitrary finite interaction `(ofArcList p.1 p.2)` is irreducibly quantified is
Turing-decidable (`ComputablePred`). -/
theorem computablePred_isIrreduciblyQuantified :
    ComputablePred fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      (ofArcList p.1 p.2).IsIrreduciblyQuantified := by
  refine (computablePred_comp computablePred_separable_exchangeable_cancel_powerCancel
    primrec_swapArcs.to_comp).of_eq fun ⟨n, L⟩ ↦ ?_
  dsimp only
  rw [ofArcList_swapArcs,
    ← isIrreduciblyQuantified_iff_of_isSwapSymmetric (ofArcList n L).isSwapSymmetric_swapClosure,
    Interaction.isIrreduciblyQuantified_swapClosure_iff]

/-- Explicit computable Boolean decision function for irreducible quantification across all arc-list
encoded finite interactions (`thm:decidable`, `main.tex:638-664`). -/
theorem exists_computable_decide_isIrreduciblyQuantified :
    ∃ decideIrred : (ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) → Bool,
      Computable decideIrred ∧
      ∀ (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))),
        decideIrred (n, L) = true ↔ (ofArcList n L).IsIrreduciblyQuantified := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp computablePred_isIrreduciblyQuantified
  refine ⟨f, hf, fun n L ↦ ?_⟩
  have h := congrFun hfeq (n, L)
  exact Iff.of_eq h.symm

end Papers.arxiv_2410_11292
