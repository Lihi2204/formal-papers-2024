module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, "Generalized
   Cayley graphs and perfect code", arXiv:2401.11180, https://arxiv.org/abs/2401.11180. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedCayley
public import Papers.arxiv_2401_11180.AbelianSubgroupCodes
public import Papers.arxiv_2401_11180.SubsetPerfectCode

/-!
# Non-Degenerate Intended-Domain Witnesses

Concrete finite-group witnesses with nontrivial involutory automorphisms (`α ^ 2 = 1`, `α ≠ 1`) and
nontrivial proper subgroups (`H ≠ ⊥`, `H ≠ ⊤`) verifying joint satisfiability of the definitions
and main theorem hypotheses in `Papers.«arxiv-2401.11180»`.

## Main declarations

- `Papers.«arxiv-2401.11180».prodFirstInvAut`,
  `Papers.«arxiv-2401.11180».prodFirstInvAut_apply`,
  `Papers.«arxiv-2401.11180».prodFirstInvAut_def`.
- `Papers.«arxiv-2401.11180».zmodFour_isSubgroupPerfectCode_witness`: witness on
  `Multiplicative (ZMod 4)` for `IsSubgroupPerfectCode` and `IsGenCayleyTransversal` with `S⁻¹ ≠ S`.
- `Papers.«arxiv-2401.11180».zmodThreeProdTwo_pro2_witness`: odd-order abelian witness on
  `Multiplicative (ZMod 3 × ZMod 2)` for `isSubgroupPerfectCode_iff_eq_omegaSet_of_odd`.
- `Papers.«arxiv-2401.11180».zmodFourProdTwo_thm3_pro5_witness`: abelian witness on
  `Multiplicative (ZMod 4 × ZMod 2)` with `H ⊈ MulAut.omegaSet α` for
  `isSubgroupPerfectCode_iff_of_commGroup` and `isSubgroupPerfectCode_subgroupOf`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.11180`, Section 2):
- Section 1 & Definition 2.8 (`main.tex:92, 211-213`): `zmodFour_isSubgroupPerfectCode_witness`.
- Proposition 2.16 (`\label{pro2}`, `main.tex:386-408`): `zmodThreeProdTwo_pro2_witness`.
- Theorem 2.17 (`\label{thm3}`, `main.tex:410-435`) and Proposition 2.21 (`\label{pro5}`,
  `main.tex:491-501`): `zmodFourProdTwo_thm3_pro5_witness`.

-/

public section

namespace Papers.arxiv_2401_11180

open Pointwise SimpleGraph

/-! ### 1. First-Coordinate Inversion on Product Cyclic Groups -/

/-- Coordinatewise automorphism `(x, y) ↦ (-x, y)` on `Multiplicative (ZMod n × ZMod m)`. -/
@[expose] def prodFirstInvAut (n m : ℕ) : MulAut (Multiplicative (ZMod n × ZMod m)) where
  toFun g := Multiplicative.ofAdd (- (Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2)
  invFun g := Multiplicative.ofAdd (- (Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2)
  left_inv g := by apply Multiplicative.toAdd.injective; ext <;> simp
  right_inv g := by apply Multiplicative.toAdd.injective; ext <;> simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [add_comm]

@[simp, grind =]
theorem prodFirstInvAut_apply (n m : ℕ) (x : ZMod n) (y : ZMod m) :
    prodFirstInvAut n m (Multiplicative.ofAdd (x, y)) = Multiplicative.ofAdd (-x, y) :=
  rfl

/-- Definitional unfolding of `prodFirstInvAut`. -/
theorem prodFirstInvAut_def (n m : ℕ) :
    prodFirstInvAut n m =
      { toFun := fun g ↦
          Multiplicative.ofAdd (- (Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2)
        invFun := fun g ↦
          Multiplicative.ofAdd (- (Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2)
        left_inv := (prodFirstInvAut n m).left_inv
        right_inv := (prodFirstInvAut n m).right_inv
        map_mul' := (prodFirstInvAut n m).map_mul' } :=
  DFunLike.ext' rfl

private theorem prodFirstInvAut_sq_eq_one (n m : ℕ) :
    (prodFirstInvAut n m) ^ 2 = 1 :=
  MulAut.sq_eq_one_iff_forall.mpr fun g ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    change prodFirstInvAut n m (prodFirstInvAut n m (Multiplicative.ofAdd (x, y))) =
      Multiplicative.ofAdd (x, y)
    rw [prodFirstInvAut_apply, prodFirstInvAut_apply, neg_neg]

/-! ### 2. Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate intended-domain witness for `IsSubgroupPerfectCode` and
`IsGenCayleyTransversal`: on `Multiplicative (ZMod 4)` under inversion `α = MulEquiv.inv _`,
`H = Subgroup.closure {ofAdd 2}` (`H ≠ ⊥`, `H ≠ ⊤`) is a subgroup perfect code with asymmetric
generalized Cayley subset `S = {ofAdd 1}` (`S⁻¹ ≠ S`) and transversal `insert 1 S`. -/
theorem zmodFour_isSubgroupPerfectCode_witness :
    let α : MulAut (Multiplicative (ZMod 4)) := MulEquiv.inv _
    let S : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 1}
    let H : Subgroup (Multiplicative (ZMod 4)) := Subgroup.closure {Multiplicative.ofAdd 2}
    α ^ 2 = 1 ∧ α ≠ 1 ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧ S⁻¹ ≠ S ∧
      IsSubgroupPerfectCode α H ∧ IsGenCayleyTransversal α H (insert 1 S) := by
  intro α S H
  have hα : α ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun x ↦ inv_inv x
  have hα_ne : α ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : MulAut (Multiplicative (ZMod 4)) ↦
      Multiplicative.toAdd (f (Multiplicative.ofAdd 1))) h
    change (-1 : ZMod 4) = 1 at h0
    revert h0; decide
  have hs : MulAut.IsGenCayleySubset α S := by
    rw [MulAut.isGenCayleySubset_mulEquivInv_iff, Set.disjoint_singleton_left]
    rintro ⟨g, hg⟩
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    have ha : (2 : ZMod 4) * a = 1 := by
      simpa [sq, two_mul] using congrArg Multiplicative.toAdd hg
    fin_cases a <;> revert ha <;> decide
  have hmemH : ∀ x : Multiplicative (ZMod 4),
      x ∈ H ↔ x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 2 := by
    intro x
    constructor
    · intro hx
      induction hx using Subgroup.closure_induction with
      | mem y hy => exact Or.inr (Set.mem_singleton_iff.mp hy)
      | one => exact Or.inl rfl
      | mul y z _ _ hy hz =>
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
      | inv y _ hy =>
        rcases hy with rfl | rfl <;> decide
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure rfl
  have hcode : IsSubgroupPerfectCode α H := by
    rw [isSubgroupPerfectCode_iff_of_commGroup hα H]
    refine ⟨?_, fun g hgH _ ↦ ?_⟩
    · ext x
      simp only [Subgroup.mem_map, hmemH]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩ <;> decide
      · rintro (rfl | rfl)
        · exact ⟨Multiplicative.ofAdd 0, Or.inl rfl, by decide⟩
        · exact ⟨Multiplicative.ofAdd 2, Or.inr rfl, by decide⟩
    · obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
      fin_cases a
      · exact False.elim (hgH ((hmemH _).mpr (Or.inl rfl)))
      · refine ⟨1, H.one_mem, ?_⟩
        rw [one_mul, MulAut.mem_genCayleyInvolutiveSet_iff]
        exact ⟨by decide, hs.notMem_omegaSet rfl⟩
      · exact False.elim (hgH ((hmemH _).mpr (Or.inr rfl)))
      · refine ⟨Multiplicative.ofAdd 2, (hmemH _).mpr (Or.inr rfl), ?_⟩
        change Multiplicative.ofAdd (2 + 3 : ZMod 4) ∈ MulAut.genCayleyInvolutiveSet α
        have h23 : (2 + 3 : ZMod 4) = 1 := by decide
        rw [h23, MulAut.mem_genCayleyInvolutiveSet_iff]
        exact ⟨by decide, hs.notMem_omegaSet rfl⟩
  have hcomp : Subgroup.IsComplement (H : Set (Multiplicative (ZMod 4))) (insert 1 S) := by
    rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
    intro g
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hsolve (t₀ t₁ : Multiplicative (ZMod 4))
        (ht₀ : t₀ ∈ insert (1 : Multiplicative (ZMod 4)) S)
        (hm₀ : Multiplicative.ofAdd a * t₀⁻¹ ∈ H)
        (hnm₁ : Multiplicative.ofAdd a * t₁⁻¹ ∉ H)
        (ht_cases : ∀ t ∈ insert (1 : Multiplicative (ZMod 4)) S, t = t₀ ∨ t = t₁) :
        ∃! t : ↑(insert (1 : Multiplicative (ZMod 4)) S),
          Multiplicative.ofAdd a * (t : Multiplicative (ZMod 4))⁻¹ ∈ (H : Set _) :=
      ⟨⟨t₀, ht₀⟩, hm₀, fun ⟨t, ht⟩ hmt ↦ Subtype.ext <|
        (ht_cases t ht).elim id fun ht1 ↦ False.elim (hnm₁ (ht1 ▸ hmt))⟩
    fin_cases a
    · exact hsolve (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (Set.mem_insert 1 S)
        ((hmemH _).mpr (Or.inl (by decide)))
        (fun hm ↦ by rcases (hmemH _).mp hm with h | h <;> revert h <;> decide)
        fun t ht ↦ by rcases ht with rfl | ht <;> [exact Or.inl rfl; exact Or.inr ht]
    · exact hsolve (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0) (Set.mem_insert_of_mem 1 rfl)
        ((hmemH _).mpr (Or.inl (by decide)))
        (fun hm ↦ by rcases (hmemH _).mp hm with h | h <;> revert h <;> decide)
        fun t ht ↦ by rcases ht with rfl | ht <;> [exact Or.inr rfl; exact Or.inl ht]
    · exact hsolve (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (Set.mem_insert 1 S)
        ((hmemH _).mpr (Or.inr (by decide)))
        (fun hm ↦ by rcases (hmemH _).mp hm with h | h <;> revert h <;> decide)
        fun t ht ↦ by rcases ht with rfl | ht <;> [exact Or.inl rfl; exact Or.inr ht]
    · exact hsolve (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0) (Set.mem_insert_of_mem 1 rfl)
        ((hmemH _).mpr (Or.inr (by decide)))
        (fun hm ↦ by rcases (hmemH _).mp hm with h | h <;> revert h <;> decide)
        fun t ht ↦ by rcases ht with rfl | ht <;> [exact Or.inr rfl; exact Or.inl ht]
  have hS_inv : S⁻¹ ≠ S := by
    intro h
    have hmem : Multiplicative.ofAdd (3 : ZMod 4) ∈ S⁻¹ := by
      rw [Set.mem_inv]
      change Multiplicative.ofAdd (-3 : ZMod 4) = Multiplicative.ofAdd 1
      decide
    rw [h] at hmem
    revert hmem; decide
  have hne_bot : H ≠ ⊥ := fun h ↦ by
    have hmem : Multiplicative.ofAdd (2 : ZMod 4) ∈ (⊥ : Subgroup (Multiplicative (ZMod 4))) :=
      h ▸ Subgroup.subset_closure rfl
    rw [Subgroup.mem_bot] at hmem
    revert hmem; decide
  have hne_top : H ≠ ⊤ := fun h ↦ by
    have hmem : Multiplicative.ofAdd (1 : ZMod 4) ∈ H := h ▸ Subgroup.mem_top _
    rcases (hmemH _).mp hmem with h0 | h0 <;> revert h0 <;> decide
  exact ⟨hα, hα_ne, hne_bot, hne_top, hS_inv, hcode,
    (isGenCayleyTransversal_insert_one_iff hs).mpr hcomp⟩

/-- Non-degenerate intended-domain witness for `isSubgroupPerfectCode_iff_eq_omegaSet_of_odd`:
on `G = Multiplicative (ZMod 3 × ZMod 2)` with `α = prodFirstInvAut 3 2` (`α ^ 2 = 1`, `α ≠ 1`),
`H = omegaSubgroup α` is a proper nontrivial subgroup of odd order `3` satisfying
`IsSubgroupPerfectCode α H`. -/
theorem zmodThreeProdTwo_pro2_witness :
    let G := Multiplicative (ZMod 3 × ZMod 2)
    let α : MulAut G := prodFirstInvAut 3 2
    let H : Subgroup G := omegaSubgroup α
    α ^ 2 = 1 ∧ α ≠ 1 ∧ Odd (Nat.card H) ∧ Nat.card H = 3 ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
      (H : Set G) = MulAut.omegaSet α ∧ IsSubgroupPerfectCode α H := by
  intro G α H
  have hα : α ^ 2 = 1 := prodFirstInvAut_sq_eq_one 3 2
  have hα_ne : α ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : MulAut G ↦
      Multiplicative.toAdd (f (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 2))))) h
    change ((-1 : ZMod 3), (0 : ZMod 2)) = ((1 : ZMod 3), (0 : ZMod 2)) at h0
    revert h0; decide
  have hmemH : ∀ g : G, g ∈ H ↔ (Multiplicative.toAdd g).2 = 0 := by
    intro g
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    rw [mem_omegaSubgroup_iff, MulAut.mem_omegaSet_iff]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective q
      have hq' := congrArg (fun z ↦ (Multiplicative.toAdd z).2) hq
      change -b + b = y at hq'
      rw [neg_add_cancel] at hq'
      exact hq'.symm
    · intro hy
      change y = 0 at hy
      subst hy
      refine ⟨Multiplicative.ofAdd (2 * x, (0 : ZMod 2)), ?_⟩
      apply Multiplicative.toAdd.injective
      change (- (-(2 * x)), -(0 : ZMod 2)) + (2 * x, (0 : ZMod 2)) = (x, (0 : ZMod 2))
      ext
      · change -(-(2 * x)) + 2 * x = x
        have h3 : (4 : ZMod 3) = 1 := by decide
        calc -(-(2 * x)) + 2 * x = (4 : ZMod 3) * x := by ring
          _ = 1 * x := by rw [h3]
          _ = x := one_mul x
      · rfl
  have hcard : Nat.card H = 3 := by
    have e : H ≃ ZMod 3 :=
      { toFun := fun g ↦ (Multiplicative.toAdd (g : G)).1
        invFun := fun x ↦ ⟨Multiplicative.ofAdd (x, 0), (hmemH _).mpr rfl⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
          have hy : y = 0 := (hmemH _).mp hg
          subst hy; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have hodd : Odd (Nat.card H) := ⟨1, hcard⟩
  have hne_bot : H ≠ ⊥ := fun h ↦ by
    have hmem : Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 2)) ∈ (⊥ : Subgroup G) :=
      h ▸ (hmemH _).mpr rfl
    rw [Subgroup.mem_bot] at hmem
    revert hmem; decide
  have hne_top : H ≠ ⊤ := fun h ↦ by
    have hmem : Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 2)) ∈ H := h ▸ Subgroup.mem_top _
    have hy : (1 : ZMod 2) = 0 := (hmemH _).mp hmem
    revert hy; decide
  have hcode : IsSubgroupPerfectCode α H :=
    (isSubgroupPerfectCode_iff_eq_omegaSet_of_odd hα hodd (coe_omegaSubgroup α).subset).mpr
      (coe_omegaSubgroup α)
  exact ⟨hα, hα_ne, hodd, hcard, hne_bot, hne_top, coe_omegaSubgroup α, hcode⟩

/-- Non-degenerate intended-domain witness for `isSubgroupPerfectCode_iff_of_commGroup` and
`isSubgroupPerfectCode_subgroupOf`: on `G = Multiplicative (ZMod 4 × ZMod 2)` with
`α = prodFirstInvAut 4 2`, `H = Subgroup.closure {ofAdd (0, 1)}`, and
`K = Subgroup.closure {ofAdd (2, 0), ofAdd (0, 1)}`, we have `H ⊈ MulAut.omegaSet α`,
`IsSubgroupPerfectCode α H`, `H ≤ K`, `K.map α = K`, and
`IsSubgroupPerfectCode (restrictAutOfMapEq α hK) (H.subgroupOf K)`. -/
theorem zmodFourProdTwo_thm3_pro5_witness :
    let G := Multiplicative (ZMod 4 × ZMod 2)
    let α : MulAut G := prodFirstInvAut 4 2
    let H : Subgroup G := Subgroup.closure {Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2))}
    let K : Subgroup G := Subgroup.closure
      {Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)),
        Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2))}
    ∃ (hK : K.map (α : G →* G) = K),
      α ^ 2 = 1 ∧ α ≠ 1 ∧ H ≠ ⊥ ∧ H ≤ K ∧ K ≠ ⊤ ∧
        ¬ ((H : Set G) ⊆ MulAut.omegaSet α) ∧
        IsSubgroupPerfectCode α H ∧
        IsSubgroupPerfectCode (restrictAutOfMapEq α hK) (H.subgroupOf K) := by
  intro G α H K
  have hα : α ^ 2 = 1 := prodFirstInvAut_sq_eq_one 4 2
  have hα_ne : α ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : MulAut G ↦
      Multiplicative.toAdd (f (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))))) h
    change ((-1 : ZMod 4), (0 : ZMod 2)) = ((1 : ZMod 4), (0 : ZMod 2)) at h0
    revert h0; decide
  have hmemH : ∀ g : G, g ∈ H ↔
      g = Multiplicative.ofAdd ((0 : ZMod 4), (0 : ZMod 2)) ∨
        g = Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) := by
    intro g
    constructor
    · intro hg
      induction hg using Subgroup.closure_induction with
      | mem y hy => exact Or.inr (Set.mem_singleton_iff.mp hy)
      | one => exact Or.inl rfl
      | mul y z _ _ hy hz =>
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
      | inv y _ hy =>
        rcases hy with rfl | rfl <;> decide
    · rintro (rfl | rfl)
      · exact H.one_mem
      · exact Subgroup.subset_closure rfl
  have hmapH : H.map (α : G →* G) = H := by
    ext x
    simp only [Subgroup.mem_map, hmemH]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩ <;> decide
    · rintro (rfl | rfl)
      · exact ⟨Multiplicative.ofAdd ((0 : ZMod 4), (0 : ZMod 2)), Or.inl rfl, by decide⟩
      · exact ⟨Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)), Or.inr rfl, by decide⟩
  have hmemK : ∀ g : G, g ∈ K ↔
      (Multiplicative.toAdd g).1 = 0 ∨ (Multiplicative.toAdd g).1 = 2 := by
    intro g
    constructor
    · intro hg
      induction hg using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl <;> simp
      | one => exact Or.inl rfl
      | mul y z _ _ hy hz =>
        obtain ⟨⟨y1, y2⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
        obtain ⟨⟨z1, z2⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
        change y1 = 0 ∨ y1 = 2 at hy
        change z1 = 0 ∨ z1 = 2 at hz
        change y1 + z1 = 0 ∨ y1 + z1 = 2
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
      | inv y _ hy =>
        obtain ⟨⟨y1, y2⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
        change y1 = 0 ∨ y1 = 2 at hy
        change -y1 = 0 ∨ -y1 = 2
        rcases hy with rfl | rfl <;> decide
    · intro hx
      obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
      change x = 0 ∨ x = 2 at hx
      have h20 : Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) ∈ K :=
        Subgroup.subset_closure (Or.inl rfl)
      have h01 : Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) ∈ K :=
        Subgroup.subset_closure (Or.inr rfl)
      rcases hx with rfl | rfl <;> fin_cases y
      · exact K.one_mem
      · exact h01
      · exact h20
      · exact (by decide : Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) *
          Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) =
          Multiplicative.ofAdd ((2 : ZMod 4), (1 : ZMod 2))) ▸ K.mul_mem h20 h01
  have hK : K.map (α : G →* G) = K := by
    ext g
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    simp only [Subgroup.mem_map, hmemK]
    constructor
    · rintro ⟨q, hq, hEq⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective q
      change a = 0 ∨ a = 2 at hq
      change x = 0 ∨ x = 2
      have hEq1 : -a = x := congrArg (fun z ↦ (Multiplicative.toAdd z).1) hEq
      rw [← hEq1]
      rcases hq with rfl | rfl <;> decide
    · intro hx
      change x = 0 ∨ x = 2 at hx
      refine ⟨Multiplicative.ofAdd (-x, y), ?_, ?_⟩
      · change -x = 0 ∨ -x = 2
        rcases hx with rfl | rfl <;> decide
      · change prodFirstInvAut 4 2 (Multiplicative.ofAdd (-x, y)) =
          Multiplicative.ofAdd (x, y)
        rw [prodFirstInvAut_apply, neg_neg]
  have hHK : H ≤ K := fun g hg ↦ by
    rcases (hmemH g).mp hg with rfl | rfl <;> rw [hmemK] <;> decide
  have hω_iff : ∀ g : G, g ∈ MulAut.omegaSet α ↔
      g = Multiplicative.ofAdd ((0 : ZMod 4), (0 : ZMod 2)) ∨
        g = Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) := by
    intro g
    rw [MulAut.mem_omegaSet_iff]
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective q
      have hq_pair : (- (-a), -b) + (a, b) = (x, y) := congrArg Multiplicative.toAdd hq
      fin_cases a <;> fin_cases b <;> revert x y hq_pair <;> decide
    · rintro (h | h) <;> [exact ⟨1, by rw [h]; decide⟩;
        exact ⟨Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)), by rw [h]; decide⟩]
  have hcode : IsSubgroupPerfectCode α H := by
    rw [isSubgroupPerfectCode_iff_of_commGroup hα H]
    refine ⟨hmapH, fun g hgH hαgg ↦ ?_⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    fin_cases x <;> fin_cases y
    · exact False.elim (hgH ((hmemH _).mpr (Or.inl rfl)))
    · exact False.elim (hgH ((hmemH _).mpr (Or.inr rfl)))
    · refine ⟨1, H.one_mem, ?_⟩
      rw [one_mul, MulAut.mem_genCayleyInvolutiveSet_iff, hω_iff]
      exact ⟨by decide, by rintro (h | h) <;> revert h <;> decide⟩
    · refine ⟨1, H.one_mem, ?_⟩
      rw [one_mul, MulAut.mem_genCayleyInvolutiveSet_iff, hω_iff]
      exact ⟨by decide, by rintro (h | h) <;> revert h <;> decide⟩
    · refine ⟨Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)), (hmemH _).mpr (Or.inr rfl), ?_⟩
      rw [MulAut.mem_genCayleyInvolutiveSet_iff, hω_iff]
      exact ⟨by decide, by rintro (h | h) <;> revert h <;> decide⟩
    · refine ⟨1, H.one_mem, ?_⟩
      rw [one_mul, MulAut.mem_genCayleyInvolutiveSet_iff, hω_iff]
      exact ⟨by decide, by rintro (h | h) <;> revert h <;> decide⟩
    · refine ⟨1, H.one_mem, ?_⟩
      rw [one_mul, MulAut.mem_genCayleyInvolutiveSet_iff, hω_iff]
      exact ⟨by decide, by rintro (h | h) <;> revert h <;> decide⟩
    · refine ⟨1, H.one_mem, ?_⟩
      rw [one_mul, MulAut.mem_genCayleyInvolutiveSet_iff, hω_iff]
      exact ⟨by decide, by rintro (h | h) <;> revert h <;> decide⟩
  have hne_bot : H ≠ ⊥ := fun h ↦ by
    have hmem : Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) ∈ (⊥ : Subgroup G) :=
      h ▸ (hmemH _).mpr (Or.inr rfl)
    rw [Subgroup.mem_bot] at hmem
    revert hmem; decide
  have hK_ne_top : K ≠ ⊤ := fun h ↦ by
    have hmem : Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)) ∈ K := h ▸ Subgroup.mem_top _
    rcases (hmemK _).mp hmem with h0 | h0 <;> revert h0 <;> decide
  have hnot_sub : ¬ ((H : Set G) ⊆ MulAut.omegaSet α) := fun hsub ↦ by
    have hω := hsub ((hmemH _).mpr (Or.inr rfl))
    rw [hω_iff] at hω
    rcases hω with h | h <;> revert h <;> decide
  exact ⟨hK, hα, hα_ne, hne_bot, hHK, hK_ne_top, hnot_sub, hcode,
    isSubgroupPerfectCode_subgroupOf hα hHK hK hcode⟩

end Papers.arxiv_2401_11180
