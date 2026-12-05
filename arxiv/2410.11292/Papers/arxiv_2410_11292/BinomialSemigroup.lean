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

public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Commutative
public import PaperLib.RingTheory.Groebner.BinomialIdeal

/-!
# Commutative Semigroup Presentations and Pure Binomial Ideals

Bridge between finitely presented commutative semigroups on `n` generators decoded from word-pair
lists `rels : List (List ℕ × List ℕ)` and pure binomial ideals in `MvPolynomial (Fin n) ℚ`,
supporting the constructive proof of Narendran & Ó'Dúnlaing (1989), Theorem 5.8 (`thm:no`,
cited in `main.tex:650`).
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open MvPolynomial

/-- Validity predicate for a word `u : List ℕ` over `n` generators: nonempty with entries `< n`. -/
def isValidWord (n : ℕ) (u : List ℕ) : Bool := !u.isEmpty && u.all (fun k ↦ decide (k < n))

/-- Defining word relations in `FreeSemigroup (Fin n)` decoded from valid pairs in `rels`. -/
def validWordRels (n : ℕ) (rels : List (List ℕ × List ℕ)) :
    Set (FreeSemigroup (Fin n) × FreeSemigroup (Fin n)) :=
  { p | (p.1.toList.map Fin.val, p.2.toList.map Fin.val) ∈ rels }

/-- Membership characterization for `validWordRels`. -/
@[simp, grind =]
lemma mem_validWordRels_iff {n : ℕ} {rels : List (List ℕ × List ℕ)}
    {p : FreeSemigroup (Fin n) × FreeSemigroup (Fin n)} :
    p ∈ validWordRels n rels ↔ (p.1.toList.map Fin.val, p.2.toList.map Fin.val) ∈ rels :=
  Iff.rfl

/-- Finitely presented commutative semigroup on `n` generators with relations `validWordRels`. -/
abbrev commPresentedSemigroup (n : ℕ) (rels : List (List ℕ × List ℕ)) : Type :=
  PresentedSemigroup (SemigroupPresentation.commRels (Fin n) ∪ validWordRels n rels)

/-- Count occurrences of each generator `0, ..., n - 1` in a word `u : List ℕ`. -/
def wordCountExp (n : ℕ) (u : List ℕ) : List ℕ := (List.range n).map u.count

/-- Definitional unfolding of `wordCountExp`. -/
lemma wordCountExp_def (n : ℕ) (u : List ℕ) : wordCountExp n u = (List.range n).map u.count := rfl

/-- Convert an exponent list `u : List ℕ` into `Fin d →₀ ℕ` via its first `d` entries. -/
noncomputable def listToExp (d : ℕ) (u : List ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin d ↦ u.getD i.1 0)

/-- Definitional unfolding of `listToExp`. -/
lemma listToExp_def (d : ℕ) (u : List ℕ) :
    listToExp d u = Finsupp.equivFunOnFinite.symm (fun i : Fin d ↦ u.getD i.1 0) := rfl

/-- Exponent-vector pairs in `(Fin n →₀ ℕ) × (Fin n →₀ ℕ)` induced by valid pairs in `rels`. -/
def validExpRels (n : ℕ) (rels : List (List ℕ × List ℕ)) :
    Set ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) :=
  { q | ∃ p ∈ validWordRels n rels,
    q.1 = (FreeSemigroup.lift FreeCommSemigroup.of p.1).toFinsupp ∧
    q.2 = (FreeSemigroup.lift FreeCommSemigroup.of p.2).toFinsupp }

private lemma lift_toFinsupp_eq_listToExp {n : ℕ} (w : FreeSemigroup (Fin n)) :
    (FreeSemigroup.lift FreeCommSemigroup.of w).toFinsupp =
      listToExp n (wordCountExp n (w.toList.map Fin.val)) := by
  ext i
  simp only [listToExp, wordCountExp, Finsupp.equivFunOnFinite_symm_apply_apply,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2, Option.map_some,
    Option.getD_some]
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    simp only [FreeSemigroup.lift_of, FreeCommSemigroup.toFinsupp_of, Finsupp.single_apply,
      FreeSemigroup.toList_of, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
      beq_iff_eq, Fin.val_inj]
    split_ifs with h <;> simp [eq_comm] at h ⊢
  | ih2 a w _ ih =>
    simp only [map_mul, FreeSemigroup.lift_of, FreeCommSemigroup.toFinsupp_mul,
      FreeCommSemigroup.toFinsupp_of, Finsupp.add_apply, Finsupp.single_apply,
      FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.map_cons,
      List.singleton_append, List.count_cons, beq_iff_eq, Fin.val_inj, ih]
    split_ifs with h <;> (simp [eq_comm] at h; omega)

/-- Characterization of `validExpRels n rels` via `isValidWord` and `wordCountExp`. -/
theorem mem_validExpRels_iff {n : ℕ} {rels : List (List ℕ × List ℕ)}
    {q : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)} :
    q ∈ validExpRels n rels ↔
      ∃ u v, (u, v) ∈ rels ∧ isValidWord n u = true ∧ isValidWord n v = true ∧
        q = (listToExp n (wordCountExp n u), listToExp n (wordCountExp n v)) := by
  have hex {u : List ℕ} (hu : isValidWord n u = true) :
      ∃ w : FreeSemigroup (Fin n), w.toList.map Fin.val = u := by
    simp only [isValidWord, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      decide_eq_true_eq] at hu
    rcases u with _ | ⟨k₀, ks⟩; · simp at hu
    refine ⟨⟨⟨k₀, hu.2 k₀ List.mem_cons_self⟩,
      ks.attach.map fun x ↦ ⟨x.1, hu.2 x.1 (List.mem_cons_of_mem _ x.2)⟩⟩, ?_⟩
    simp [FreeSemigroup.toList_def, List.map_attach_eq_pmap, List.map_pmap]
  constructor
  · rintro ⟨⟨w₁, w₂⟩, hw, hq1, hq2⟩
    exact ⟨w₁.toList.map Fin.val, w₂.toList.map Fin.val, hw, by simp [isValidWord],
      by simp [isValidWord], by ext1 <;> simp [hq1, hq2, lift_toFinsupp_eq_listToExp]⟩
  · rintro ⟨u, v, huv, hu, hv, rfl⟩
    obtain ⟨w₁, hw₁⟩ := hex hu; obtain ⟨w₂, hw₂⟩ := hex hv
    exact ⟨(w₁, w₂), by simpa [validWordRels, hw₁, hw₂] using huv,
      by simp [lift_toFinsupp_eq_listToExp, hw₁], by simp [lift_toFinsupp_eq_listToExp, hw₂]⟩

/-- Canonical surjective semigroup homomorphism from `FreeCommSemigroup (Fin n)` onto
`commPresentedSemigroup n rels` induced by `commRelsMulEquivFreeCommSemigroup`. -/
noncomputable def expSemigroupHom (n : ℕ) (rels : List (List ℕ × List ℕ)) :
    FreeCommSemigroup (Fin n) →ₙ* commPresentedSemigroup n rels :=
  let R := SemigroupPresentation.commRels (Fin n) ∪ validWordRels n rels
  (PresentedSemigroup.lift (PresentedSemigroup.of R) fun _ _ h ↦ by
      rw [show FreeSemigroup.lift (PresentedSemigroup.of R) = PresentedSemigroup.mk R from
        FreeSemigroup.hom_ext (funext fun _ ↦ rfl)]
      exact PresentedSemigroup.mk_eq_mk_of_mem (Or.inl h)).comp
    (PresentedSemigroup.commRelsMulEquivFreeCommSemigroup (Fin n)).symm.toMulHom

private lemma expSemigroupHom_lift (n : ℕ) (rels : List (List ℕ × List ℕ))
    (w : FreeSemigroup (Fin n)) :
    expSemigroupHom n rels (FreeSemigroup.lift FreeCommSemigroup.of w) =
      PresentedSemigroup.mk (SemigroupPresentation.commRels (Fin n) ∪ validWordRels n rels) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 i => simp [expSemigroupHom]
  | ih2 i w _ ih => rw [map_mul, map_mul, ih]; simp [expSemigroupHom]

/-- `expSemigroupHom n rels` is surjective. -/
theorem expSemigroupHom_surjective (n : ℕ) (rels : List (List ℕ × List ℕ)) :
    Function.Surjective (expSemigroupHom n rels) := fun s ↦ by
  induction s using PresentedSemigroup.inductionOn with
  | h w => exact ⟨FreeSemigroup.lift FreeCommSemigroup.of w, expSemigroupHom_lift n rels w⟩

/-- Equality under `expSemigroupHom n rels` is equivalent to `PureBinomialEquiv` of exponent
vectors under `validExpRels n rels`. -/
theorem expSemigroupHom_eq_iff_pureBinomialEquiv (n : ℕ) (rels : List (List ℕ × List ℕ))
    (x y : FreeCommSemigroup (Fin n)) :
    expSemigroupHom n rels x = expSemigroupHom n rels y ↔
      PureBinomialEquiv (validExpRels n rels) x.toFinsupp y.toFinsupp := by
  let R := SemigroupPresentation.commRels (Fin n) ∪ validWordRels n rels
  let P := validExpRels n rels
  let φ : FreeSemigroup (Fin n) →ₙ* FreeCommSemigroup (Fin n) :=
    FreeSemigroup.lift FreeCommSemigroup.of
  constructor
  · intro heq
    let cExp : Con (FreeCommSemigroup (Fin n)) :=
      { r := fun a b ↦ PureBinomialEquiv P a.toFinsupp b.toFinsupp
        iseqv := ⟨fun _ ↦ PureBinomialEquiv.refl P _, PureBinomialEquiv.symm,
          PureBinomialEquiv.trans⟩
        mul' := PureBinomialEquiv.add }
    have hR : SemigroupPresentation.con R ≤ cExp.comap φ (fun _ _ ↦ map_mul φ _ _) := by
      refine Con.conGen_le.mpr fun u v huv ↦ ?_
      rcases huv with ⟨⟨i, j⟩, hpair⟩ | hval
      · cases hpair
        change PureBinomialEquiv P (φ _).toFinsupp (φ _).toFinsupp
        simp only [φ, map_mul, FreeSemigroup.lift_of, FreeCommSemigroup.toFinsupp_mul, add_comm]
        exact PureBinomialEquiv.refl P _
      · exact PureBinomialEquiv.of_mem (P := P) (p := ((φ u).toFinsupp, (φ v).toFinsupp))
          ⟨(u, v), hval, rfl, rfl⟩
    have hex (z : FreeCommSemigroup (Fin n)) : ∃ wz, φ wz = z := by
      have hz := (PresentedSemigroup.commRelsMulEquivFreeCommSemigroup (Fin n)).apply_symm_apply z
      generalize (PresentedSemigroup.commRelsMulEquivFreeCommSemigroup (Fin n)).symm z = q at hz
      induction q using PresentedSemigroup.inductionOn with
      | h w => exact ⟨w, by simpa [φ] using hz⟩
    obtain ⟨wx, rfl⟩ := hex x; obtain ⟨wy, rfl⟩ := hex y
    rw [expSemigroupHom_lift, expSemigroupHom_lift] at heq
    exact hR (PresentedSemigroup.mk_eq_mk_iff.mp heq)
  · intro hequiv
    suffices ∀ u v : Fin n →₀ ℕ, PureBinomialEquiv P u v → ∀ (hu : u ≠ 0) (hv : v ≠ 0),
        expSemigroupHom n rels ⟨u, hu⟩ = expSemigroupHom n rels ⟨v, hv⟩ from
      this x.toFinsupp y.toFinsupp hequiv x.toFinsupp_ne_zero y.toFinsupp_ne_zero
    intro u v heq
    induction heq with
    | refl => intro _ _; rfl
    | @tail b c _ hbc ih =>
      intro hu hc
      obtain ⟨w, p, ⟨⟨w₁, w₂⟩, hmem, h1, h2⟩, hcase⟩ := hbc
      have hp1 : p.1 ≠ 0 := h1 ▸ (φ w₁).toFinsupp_ne_zero
      have hp2 : p.2 ≠ 0 := h2 ▸ (φ w₂).toFinsupp_ne_zero
      have hb : b ≠ 0 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hp1, hp2]
      rw [ih hu hb]
      have hp_eq : expSemigroupHom n rels ⟨p.1, hp1⟩ = expSemigroupHom n rels ⟨p.2, hp2⟩ := by
        rw [show (⟨p.1, hp1⟩ : FreeCommSemigroup (Fin n)) = φ w₁ from FreeCommSemigroup.ext h1,
          show (⟨p.2, hp2⟩ : FreeCommSemigroup (Fin n)) = φ w₂ from FreeCommSemigroup.ext h2,
          expSemigroupHom_lift, expSemigroupHom_lift]
        exact PresentedSemigroup.mk_eq_mk_of_mem (Or.inr hmem)
      have hadd (a₁ a₂ : Fin n →₀ ℕ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
          (heqa : expSemigroupHom n rels ⟨a₁, ha₁⟩ = expSemigroupHom n rels ⟨a₂, ha₂⟩)
          (hwa₁ : w + a₁ ≠ 0) (hwa₂ : w + a₂ ≠ 0) :
          expSemigroupHom n rels ⟨w + a₁, hwa₁⟩ = expSemigroupHom n rels ⟨w + a₂, hwa₂⟩ := by
        rcases eq_or_ne w 0 with rfl | hw
        · rw [show (⟨0 + a₁, hwa₁⟩ : FreeCommSemigroup (Fin n)) = ⟨a₁, ha₁⟩ by ext; simp,
            show (⟨0 + a₂, hwa₂⟩ : FreeCommSemigroup (Fin n)) = ⟨a₂, ha₂⟩ by ext; simp, heqa]
        · rw [show (⟨w + a₁, hwa₁⟩ : FreeCommSemigroup (Fin n)) = ⟨w, hw⟩ * ⟨a₁, ha₁⟩ from rfl,
            show (⟨w + a₂, hwa₂⟩ : FreeCommSemigroup (Fin n)) = ⟨w, hw⟩ * ⟨a₂, ha₂⟩ from rfl,
            map_mul, map_mul, heqa]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadd p.1 p.2 hp1 hp2 hp_eq hb hc
      · exact hadd p.2 p.1 hp2 hp1 hp_eq.symm hb hc

/-- Herzog's congruence ideal of `pureBinomialAddCon P` coincides with `pureBinomialIdeal ℚ P`. -/
theorem pureBinomialIdeal_eq_addCon_binomialIdeal (n : ℕ)
    (P : Set ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) :
    pureBinomialIdeal ℚ P = (pureBinomialAddCon P).binomialIdeal ℚ :=
  (pureBinomialIdeal_eq_ker_mapDomainRingHom ℚ P).trans
    (AddCon.ker_mapDomainRingHom_eq_binomialIdeal ℚ (pureBinomialAddCon P))

/-- Equality in `commPresentedSemigroup n rels` for nonzero exponent vectors `α, β` is equivalent
to `X^α - X^β ∈ MvPolynomial.pureBinomialIdeal ℚ (validExpRels n rels)`. -/
theorem expSemigroupHom_eq_iff_mem_pureBinomialIdeal (n : ℕ) (rels : List (List ℕ × List ℕ))
    {α β : Fin n →₀ ℕ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    expSemigroupHom n rels ⟨α, hα⟩ = expSemigroupHom n rels ⟨β, hβ⟩ ↔
      monomial α (1 : ℚ) - monomial β 1 ∈ pureBinomialIdeal ℚ (validExpRels n rels) :=
  (expSemigroupHom_eq_iff_pureBinomialEquiv n rels ⟨α, hα⟩ ⟨β, hβ⟩).trans
    monomial_sub_monomial_mem_pureBinomialIdeal_iff.symm

/-- Cancellativity of `commPresentedSemigroup n rels` is equivalent to generator cancellation of
binomials `X^(e_i + u) - X^(e_i + v)` for all variables `i : Fin n` and nonzero `u, v`. -/
theorem isCancelMul_commPresentedSemigroup_iff (n : ℕ) (rels : List (List ℕ × List ℕ)) :
    IsCancelMul (commPresentedSemigroup n rels) ↔
      ∀ (i : Fin n) (u v : Fin n →₀ ℕ), u ≠ 0 → v ≠ 0 →
        monomial (Finsupp.single i 1 + u) (1 : ℚ) - monomial (Finsupp.single i 1 + v) 1 ∈
          pureBinomialIdeal ℚ (validExpRels n rels) →
        monomial u (1 : ℚ) - monomial v 1 ∈ pureBinomialIdeal ℚ (validExpRels n rels) := by
  let S := commPresentedSemigroup n rels
  let R := SemigroupPresentation.commRels (Fin n) ∪ validWordRels n rels
  have hcomm (a b : S) : a * b = b * a := by
    obtain ⟨x, rfl⟩ := expSemigroupHom_surjective n rels a
    obtain ⟨y, rfl⟩ := expSemigroupHom_surjective n rels b
    rw [← map_mul, ← map_mul, mul_comm]
  constructor
  · intro hcancel i u v hu hv hmem
    have hmul : expSemigroupHom n rels (FreeCommSemigroup.of i * ⟨u, hu⟩) =
        expSemigroupHom n rels (FreeCommSemigroup.of i * ⟨v, hv⟩) := by
      rw [expSemigroupHom_eq_iff_pureBinomialEquiv,
        ← monomial_sub_monomial_mem_pureBinomialIdeal_iff (R := ℚ)]
      simpa [FreeCommSemigroup.toFinsupp_mul, FreeCommSemigroup.toFinsupp_of] using hmem
    rw [map_mul, map_mul] at hmul
    have hxy := hcancel.toIsLeftCancelMul.mul_left_cancel _ hmul
    rwa [expSemigroupHom_eq_iff_pureBinomialEquiv,
      ← monomial_sub_monomial_mem_pureBinomialIdeal_iff (R := ℚ)] at hxy
  · intro hall
    have hgen (i : Fin n) (a b : S)
        (hab : PresentedSemigroup.of R i * a = PresentedSemigroup.of R i * b) : a = b := by
      obtain ⟨x, rfl⟩ := expSemigroupHom_surjective n rels a
      obtain ⟨y, rfl⟩ := expSemigroupHom_surjective n rels b
      rw [show PresentedSemigroup.of R i = expSemigroupHom n rels (FreeCommSemigroup.of i) by
          simp [expSemigroupHom, R],
        ← map_mul, ← map_mul, expSemigroupHom_eq_iff_pureBinomialEquiv,
        ← monomial_sub_monomial_mem_pureBinomialIdeal_iff (R := ℚ)] at hab
      rw [expSemigroupHom_eq_iff_pureBinomialEquiv,
        ← monomial_sub_monomial_mem_pureBinomialIdeal_iff (R := ℚ)]
      exact hall i x.toFinsupp y.toFinsupp x.toFinsupp_ne_zero y.toFinsupp_ne_zero hab
    have hleft : IsLeftCancelMul S := ⟨fun c a b hcab ↦ by
      dsimp only at hcab
      induction c using PresentedSemigroup.inductionOn with
      | h w =>
        induction w using FreeSemigroup.recOnMul with
        | ih1 i => exact hgen i a b hcab
        | ih2 i w _ ih =>
          rw [map_mul, PresentedSemigroup.mk_of, mul_assoc, mul_assoc] at hcab
          exact ih (hgen i _ _ hcab)⟩
    exact { toIsLeftCancelMul := hleft
            toIsRightCancelMul := ⟨fun c a b hacb ↦ hleft.mul_left_cancel c (by
              dsimp only at hacb ⊢; rwa [hcomm c a, hcomm c b])⟩ }

end Papers.arxiv_2410_11292
