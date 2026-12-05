module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Sequenceable.ProductInt
public import Papers.arxiv_2407_15785.Defs
public import Papers.arxiv_2407_15785.DicyclicMinkowski

import Papers.arxiv_2407_15785.Cramer
import Papers.arxiv_2407_15785.SemidirectSequencing
import Papers.arxiv_2407_15785.WeakFreimanSemidirect
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Sequencing Theorems for Modular Semidirect, Dihedral, and Dicyclic Groups

Formalization of the remaining main results of Section 3 of Costa–Della Fiore (`arXiv:2407.15785`):
- `isSubsetSequenceable_semidirect_zmod_of_primeFactors_gt`: sequenceability of small `1`-free
  subsets of `(Multiplicative (ZMod m)) ⋊[φ] (Multiplicative H)` under Property `(*)` when all
  prime factors of `m` exceed `S.card!`.
- `isSubsetSequenceable_generalizedDihedral_int` and
  `isSubsetSequenceable_dihedralGroup_of_primeFactors_gt`: unconditional sequenceability (under
  standard Lean axioms) in `Dih(ℤ)` (Remark 2.3(1)) and `DihedralGroup m \ {1}` when all prime
  factors of `m` exceed `S.card!`.
- `dicyclicSemidirect_relations` and `isSubsetSequenceable_dicyclicSemidirect_int`: generator
  relations and strong sequenceability of `(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative
  (ZMod 4))` (Remark 3.7).
- `isSubsetSequenceable_quaternionGroup_of_primeFactors_gt`: sequenceability of small `1`-free
  subsets of `QuaternionGroup m` when `0 < m` and all prime factors of `m` exceed `S.card ^ S.card`.
- Concrete joint non-vacuity witnesses (rank-`2` `3 × 3` Cramer system, modular dihedral
  semidirect weak Freiman rectification and sequenceability on `ZMod 7`, direct-product additive
  rectification on `ZMod 5 × ZMod 2`, unconditional mixed `Z ∪ N ∪ P ∪ F` sequenceability in
  `(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))`, `ZMod 5`, `DihedralGroup 7`,
  `QuaternionGroup 5`, and `QuaternionGroup 29`).
-/

public section

namespace Papers.arxiv_2407_15785

open Multiplicative (toAdd ofAdd)

universe u

private lemma partialProd_comp_monoidHom {V W : Type*} [Group V] [Group W] (f : V →* W)
    {n : ℕ} (a : Fin n → V) (i : Fin n) :
    partialProd (f ∘ a) i = f (partialProd a i) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialProd_mk_succ, Function.comp_apply, ih (Nat.lt_of_succ_lt hk), partialProd_mk_succ,
      map_mul]

private lemma isSubsetSequenceable_image_monoidHom {V W : Type*} [Group V] [Group W]
    (f : V →* W) (hf : Function.Injective f) {S : Set V} (hS : IsSubsetSequenceable S) :
    IsSubsetSequenceable (f '' S) := by
  obtain ⟨n, a, ha⟩ := hS
  refine ⟨n, f ∘ a, hf.comp ha.injective, ?_, fun i j hij ↦ ha.partialProd_injective ?_,
    fun i hi h0 ↦ ?_⟩
  · rw [Set.range_comp, ha.range_eq]
  · rw [partialProd_comp_monoidHom, partialProd_comp_monoidHom] at hij
    exact hf hij
  · rw [partialProd_comp_monoidHom, ← map_one f] at h0
    exact ha.partialProd_ne_one hi (hf h0)

/-! ### 1. Semidirect Product Sequenceability Bound (Sec. 3.1) -/

/-- If `H : Type u` is an abelian group satisfying `GrahamSubsetConjectureFor H`,
`φ : Multiplicative H →* MulAut (Multiplicative (ZMod m))` satisfies Property `(*)`, and
`AddCommGroup.KravitzProdIntSequencingHypothesis.{u}` holds, then every finite subset
`S ⊆ ((Multiplicative (ZMod m)) ⋊[φ] (Multiplicative H)) \ {1}` is subset-sequenceable
whenever every prime factor of `m` exceeds `S.card!`. -/
theorem isSubsetSequenceable_semidirect_zmod_of_primeFactors_gt
    {H : Type u} [AddCommGroup H]
    (hNK : AddCommGroup.KravitzProdIntSequencingHypothesis.{u})
    {m : ℕ} (φ : Multiplicative H →* MulAut (Multiplicative (ZMod m)))
    (hφ : HasSignAction φ) (hH : GrahamSubsetConjectureFor H)
    (S : Finset ((Multiplicative (ZMod m)) ⋊[φ] (Multiplicative H)))
    (h1 : (1 : (Multiplicative (ZMod m)) ⋊[φ] (Multiplicative H)) ∉ S)
    (hm : ∀ p ∈ m.primeFactors, S.card.factorial < p) :
    IsSubsetSequenceable (S : Set ((Multiplicative (ZMod m)) ⋊[φ] (Multiplicative H))) := by
  obtain ⟨S', h1', _, hiso⟩ := exists_areFullWeakMulFreimanIso_semidirect_int φ hφ S h1 hm
  exact hiso.isSubsetSequenceable_iff.mpr
    (isSubsetSequenceable_semidirect_int hNK (signLift φ hφ) (signLift_hasSignAction φ hφ)
      hH S' h1')

/-! ### 2. Unconditional Dihedral Group Sequenceability (Rem. 2.3(1), Cor. 3.5) -/

/-- Graham's subset sequenceability conjecture holds unconditionally for `ZMod 2`. -/
theorem grahamSubsetConjectureFor_zmod_two : GrahamSubsetConjectureFor (ZMod 2) := by
  rw [grahamSubsetConjectureFor_iff]
  intro A h0
  have hsub : A ⊆ Finset.univ.erase (0 : ZMod 2) := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hx0 ↦ h0 (hx0 ▸ hx), Finset.mem_univ x⟩
  have hle : A.card ≤ 1 := (Finset.card_le_card hsub).trans (by decide)
  interval_cases hc : A.card
  · rw [Finset.card_eq_zero.mp hc, Finset.coe_empty]
    exact isAddSubsetSequenceable_empty
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    rw [hx, Finset.coe_singleton]
    exact isAddSubsetSequenceable_singleton x

private lemma mult_zmod2_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = ofAdd 1 := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hx (toAdd g) with h | h
  · exact Or.inl (toAdd.injective (by simpa using h))
  · exact Or.inr (toAdd.injective (by simpa using h))

private lemma hasSignAction_generalizedDihedral_int :
    HasSignAction (GeneralizedDihedral.action (Multiplicative ℤ)) := by
  rw [hasSignAction_iff]
  intro g
  rcases mult_zmod2_cases g with rfl | rfl
  · exact Or.inl (GeneralizedDihedral.action_ofAdd_zero _)
  · exact Or.inr (MulEquiv.ext fun x ↦ by
      rw [GeneralizedDihedral.action_ofAdd_one, GeneralizedDihedral.invAut_apply, invAut_apply])

private lemma generalizedDihedral_action_ofAdd_one_ne_one :
    GeneralizedDihedral.action (Multiplicative ℤ) (ofAdd 1) ≠ 1 := by
  intro h
  have := congrArg toAdd (DFunLike.congr_fun h (ofAdd (1 : ℤ)))
  simp [GeneralizedDihedral.action_ofAdd_one] at this

/-- Every finite subset of `Dih(ℤ) \ {1}` (`GeneralizedDihedral (Multiplicative ℤ) \ {1}`) is
unconditionally subset-sequenceable under standard Lean axioms. -/
theorem isSubsetSequenceable_generalizedDihedral_int
    (S : Finset (GeneralizedDihedral (Multiplicative ℤ)))
    (h1 : (1 : GeneralizedDihedral (Multiplicative ℤ)) ∉ S) :
    IsSubsetSequenceable (S : Set (GeneralizedDihedral (Multiplicative ℤ))) := by
  classical
  by_cases hF : ∃ x ∈ S, GeneralizedDihedral.action (Multiplicative ℤ) x.right ≠ 1
  · exact isSubsetSequenceable_semidirect_int_of_nonempty_flip
      (GeneralizedDihedral.action (Multiplicative ℤ)) hasSignAction_generalizedDihedral_int
      grahamSubsetConjectureFor_zmod_two S h1 hF
  · have hright1 : ∀ x ∈ S, x.right = 1 := by
      intro x hx
      have hact : GeneralizedDihedral.action (Multiplicative ℤ) x.right = 1 := by
        by_contra hne
        exact hF ⟨x, hx, hne⟩
      rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨g, hg⟩ | ⟨g, hg⟩
      · simp [hg]
      · exfalso
        rw [hg, GeneralizedDihedral.right_refl] at hact
        exact generalizedDihedral_action_ofAdd_one_ne_one hact
    let S₀ : Finset ℤ := S.image fun x ↦ toAdd x.left
    have h0 : (0 : ℤ) ∉ S₀ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxS, hx0⟩
      exact h1 ((SemidirectProduct.ext (toAdd.injective (by simpa using hx0))
        (hright1 x hxS) : x = 1) ▸ hxS)
    have hseq₀ : IsSubsetSequenceable (ofAdd '' (S₀ : Set ℤ)) :=
      (isSubsetSequenceable_multiplicative_iff (S₀ : Set ℤ)).mpr
        (Finset.isAddSubsetSequenceable_int S₀ h0)
    have himg : (SemidirectProduct.inl : Multiplicative ℤ →*
        GeneralizedDihedral (Multiplicative ℤ)) '' (ofAdd '' (S₀ : Set ℤ)) =
        (S : Set (GeneralizedDihedral (Multiplicative ℤ))) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, Finset.mem_image, S₀]
      constructor
      · rintro ⟨_, ⟨_, ⟨y, hyS, rfl⟩, rfl⟩, rfl⟩
        convert hyS using 1
        ext <;> simp [hright1 y hyS]
      · intro hxS
        refine ⟨x.left, ⟨toAdd x.left, ⟨x, hxS, rfl⟩, ofAdd_toAdd x.left⟩, ?_⟩
        ext <;> simp [hright1 x hxS]
    exact himg ▸ isSubsetSequenceable_image_monoidHom SemidirectProduct.inl
      SemidirectProduct.inl_injective hseq₀

private lemma neg_one_ne_one_zmod {m : ℕ} (hm1 : m ≠ 1) (hm2 : m ≠ 2) :
    (-1 : ZMod m) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    have := congrArg (· + (1 : ZMod m)) h
    rw [neg_add_cancel, one_add_one_eq_two] at this
    exact this.symm
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact absurd h2 (by decide)
  · have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega

private lemma signLift_dihedralSignAction_eq {m : ℕ} (hm1 : m ≠ 1) (hm2 : m ≠ 2) :
    signLift (dihedralSignAction m) (dihedralSignAction_hasSignAction m) =
      GeneralizedDihedral.action (Multiplicative ℤ) := by
  refine MonoidHom.ext fun g ↦ MulEquiv.ext fun x ↦ ?_
  rcases mult_zmod2_cases g with rfl | rfl
  · simp
  · have hne : dihedralSignAction m (ofAdd (1 : ZMod 2)) ≠ 1 := by
      intro heq
      have := congrArg toAdd (DFunLike.congr_fun heq (ofAdd (1 : ZMod m)))
      rw [dihedralSignAction_ofAdd_one, invAut_apply, toAdd_inv, toAdd_ofAdd] at this
      change (-1 : ZMod m) = toAdd ((1 : MulAut (Multiplicative (ZMod m))) (ofAdd 1)) at this
      simp only [MulAut.one_apply, toAdd_ofAdd] at this
      exact neg_one_ne_one_zmod hm1 hm2 this
    rw [signLift_apply_of_ne_one _ _ hne, GeneralizedDihedral.action_ofAdd_one,
      invAut_apply, GeneralizedDihedral.invAut_apply]

/-- Any finite subset `S ⊆ DihedralGroup m \ {1}` is unconditionally subset-sequenceable under
standard Lean axioms whenever every prime factor of `m` exceeds `S.card!`. -/
theorem isSubsetSequenceable_dihedralGroup_of_primeFactors_gt
    {m : ℕ} (S : Finset (DihedralGroup m)) (h1 : (1 : DihedralGroup m) ∉ S)
    (hm : ∀ p ∈ m.primeFactors, S.card.factorial < p) :
    IsSubsetSequenceable (S : Set (DihedralGroup m)) := by
  classical
  by_cases hcard : S.card ≤ 1
  · interval_cases hc : S.card
    · rw [Finset.card_eq_zero.mp hc, Finset.coe_empty]
      exact isSubsetSequenceable_empty
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      rw [hx, Finset.coe_singleton]
      exact isSubsetSequenceable_singleton x
  · have hc2 : 2 ≤ S.card := by omega
    have hm1 : m ≠ 1 := by
      rintro rfl
      have hsub : S ⊆ Finset.univ.erase (1 : DihedralGroup 1) := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hx1 ↦ h1 (hx1 ▸ hx), Finset.mem_univ x⟩
      have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by decide)
      omega
    have hm2 : m ≠ 2 := by
      rintro rfl
      have hlt := hm 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_refl 2, by decide⟩)
      have h2le : 2 ≤ S.card.factorial := Nat.self_le_factorial 2 |>.trans (Nat.factorial_le hc2)
      omega
    let e := dihedralGroupMulEquivSemidirect m
    let S₁ := S.image e
    have h1₁ : (1 : (Multiplicative (ZMod m)) ⋊[dihedralSignAction m]
        (Multiplicative (ZMod 2))) ∉ S₁ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw1⟩
      exact h1 ((e.injective (hw1.trans (map_one e).symm)) ▸ hwS)
    have hm₁ : ∀ p ∈ m.primeFactors, S₁.card.factorial < p := by
      rwa [Finset.card_image_of_injective S e.injective]
    obtain ⟨S', h1', hcard', hiso⟩ := exists_areFullWeakMulFreimanIso_semidirect_int
      (dihedralSignAction m) (dihedralSignAction_hasSignAction m) S₁ h1₁ hm₁
    have himg : (e '' (S : Set (DihedralGroup m))) = (S₁ : Set _) := by ext; simp [S₁]
    have hact := signLift_dihedralSignAction_eq hm1 hm2
    have hseq₁ : IsSubsetSequenceable
        (S₁ : Set ((Multiplicative (ZMod m)) ⋊[dihedralSignAction m]
          (Multiplicative (ZMod 2)))) := by
      revert S' h1' hcard' hiso
      rw [hact]
      intro S' h1' _ hiso
      exact hiso.isSubsetSequenceable_iff.mpr (isSubsetSequenceable_generalizedDihedral_int S' h1')
    exact (e.isSubsetSequenceable_image (S : Set (DihedralGroup m))).mp (himg ▸ hseq₁)

/-! ### 3. Dicyclic Semidirect Product and Dicyclic Group Sequenceability -/

/-- Generators `r = inl (ofAdd 1)` and `s = inr (ofAdd 1)` of
`(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))` satisfy the dicyclic relations
(`r * s = s * r⁻¹` and `s ^ 4 = 1`) and generate the entire group. -/
theorem dicyclicSemidirect_relations :
    let r : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)) :=
      SemidirectProduct.inl (ofAdd 1)
    let s : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)) :=
      SemidirectProduct.inr (ofAdd 1)
    r * s = s * r⁻¹ ∧ s * r * s⁻¹ = r⁻¹ ∧ s ^ 4 = 1 ∧ Subgroup.closure ({r, s} : Set _) = ⊤ := by
  intro r s
  have hrs : r * s = s * r⁻¹ := by
    ext
    · simp only [r, s, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
        SemidirectProduct.inv_left, map_one, MulAut.one_apply, mul_one, one_mul, inv_one,
        dicyclicAction_ofAdd_one, invAut_apply, inv_inv]
    · simp [r, s]
  have hsr : s * r * s⁻¹ = r⁻¹ := by
    have hs_inv : s⁻¹ = SemidirectProduct.inr (ofAdd (3 : ZMod 4)) := by
      ext
      · simp [s, SemidirectProduct.inv_left]
      · decide
    ext
    · simp [r, s, hs_inv]
    · simp [r, s]
  have hs4 : s ^ 4 = 1 := by
    have hpow : ∀ n : ℕ, s ^ n = SemidirectProduct.inr (ofAdd (n : ZMod 4)) := by
      intro n
      induction n with
      | zero => simp [s]
      | succ n ih =>
        rw [pow_succ, ih, ← map_mul, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
    rw [hpow]
    simp [show (4 : ZMod 4) = 0 from rfl]
  refine ⟨hrs, hsr, hs4, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, d⟩ _
  have hr : r ∈ Subgroup.closure ({r, s} : Set _) := Subgroup.subset_closure (by simp)
  have hs : s ∈ Subgroup.closure ({r, s} : Set _) := Subgroup.subset_closure (by simp)
  have hxp : SemidirectProduct.inl x = r ^ toAdd x := by
    rw [← MonoidHom.map_zpow]
    congr 1
    exact toAdd.injective (by simp)
  have hdp : SemidirectProduct.inr d = s ^ (toAdd d).val := by
    rw [← MonoidHom.map_pow]
    congr 1
    exact toAdd.injective (by simp)
  have hsplit : (⟨x, d⟩ : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))) =
      SemidirectProduct.inl x * SemidirectProduct.inr d := by
    ext <;> simp
  rw [hsplit, hxp, hdp]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hr (toAdd x)) (Subgroup.pow_mem _ hs (toAdd d).val)

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  exact hx x

private lemma mult_zmod4_cases (d : Multiplicative (ZMod 4)) :
    d = 1 ∨ d = ofAdd 1 ∨ d = ofAdd 2 ∨ d = ofAdd 3 := by
  rcases zmod4_cases (toAdd d) with h | h | h | h
  · exact Or.inl (toAdd.injective (by simpa using h))
  · exact Or.inr (Or.inl (toAdd.injective (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (toAdd.injective (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (toAdd.injective (by simpa using h))))

/-- Universal property of `(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))`: it is
the group presented by generators `r, s` subject to the two relations `r * s = s * r⁻¹` and
`s ^ 4 = 1`. -/
theorem dicyclicSemidirect_existsUnique_hom {G : Type*} [Group G] (r₀ s₀ : G)
    (hrs : r₀ * s₀ = s₀ * r₀⁻¹) (hs4 : s₀ ^ 4 = 1) :
    ∃! f : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)) →* G,
      f (SemidirectProduct.inl (ofAdd 1)) = r₀ ∧
      f (SemidirectProduct.inr (ofAdd 1)) = s₀ := by
  let fL : Multiplicative ℤ →* G :=
    { toFun := fun x ↦ r₀ ^ toAdd x
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [zpow_add] }
  let fR : Multiplicative (ZMod 4) →* G :=
    { toFun := fun d ↦ s₀ ^ (toAdd d).val
      map_one' := by simp
      map_mul' := fun d₁ d₂ ↦ by
        have hpow : ∀ n : ℕ, s₀ ^ (n % 4) = s₀ ^ n := fun n ↦ by
          conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hs4, one_pow, one_mul]
        rw [toAdd_mul, ZMod.val_add, hpow, pow_add] }
  have hconj1 : s₀ * r₀ * s₀⁻¹ = r₀⁻¹ := by
    have hsr : s₀ * r₀ = r₀⁻¹ * s₀ := by
      calc s₀ * r₀ = r₀⁻¹ * (r₀ * s₀) * r₀ := by simp
        _ = r₀⁻¹ * (s₀ * r₀⁻¹) * r₀ := by rw [hrs]
        _ = r₀⁻¹ * s₀ := by simp [mul_assoc]
    rw [hsr, mul_assoc, mul_inv_cancel, mul_one]
  have hconj_zpow : ∀ n : ℤ, s₀ * r₀ ^ n * s₀⁻¹ = r₀ ^ (-n) := fun n ↦ by
    calc s₀ * r₀ ^ n * s₀⁻¹ = (s₀ * r₀ * s₀⁻¹) ^ n := by rw [← conj_zpow]
      _ = (r₀⁻¹) ^ n := by rw [hconj1]
      _ = r₀ ^ (-n) := by rw [inv_zpow, ← zpow_neg]
  have hfR (d : Multiplicative (ZMod 4)) : fR d = s₀ ^ (toAdd d).val := rfl
  let f : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)) →* G :=
    SemidirectProduct.lift fL fR fun g ↦ by
      refine MonoidHom.ext fun x ↦ ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      change r₀ ^ toAdd (dicyclicAction g x) = fR g * r₀ ^ toAdd x * (fR g)⁻¹
      rcases mult_zmod4_cases g with rfl | rfl | rfl | rfl
      · simp [hfR]
      · have h1 : (1 : ZMod 4).val = 1 := by decide
        rw [hfR, toAdd_ofAdd, h1, pow_one, dicyclicAction_ofAdd_one, invAut_apply, toAdd_inv]
        exact (hconj_zpow (toAdd x)).symm
      · have h2 : (2 : ZMod 4).val = 2 := by decide
        have hs2 : s₀ ^ 2 * r₀ ^ toAdd x * (s₀ ^ 2)⁻¹ = r₀ ^ toAdd x := by
          calc s₀ ^ 2 * r₀ ^ toAdd x * (s₀ ^ 2)⁻¹
              = s₀ * (s₀ * r₀ ^ toAdd x * s₀⁻¹) * s₀⁻¹ := by
                  simp only [pow_two, mul_inv_rev, mul_assoc]
            _ = s₀ * r₀ ^ (-toAdd x) * s₀⁻¹ := by rw [hconj_zpow]
            _ = r₀ ^ (- -toAdd x) := hconj_zpow (-toAdd x)
            _ = r₀ ^ toAdd x := by simp
        have hact2 : dicyclicAction (ofAdd (2 : ZMod 4)) = 1 := by
          rw [dicyclicAction_def, toAdd_ofAdd, h2]; simp
        rw [hfR, toAdd_ofAdd, h2, hact2, MulAut.one_apply]
        exact hs2.symm
      · have h3 : (3 : ZMod 4).val = 3 := by decide
        have hs3 : s₀ ^ 3 * r₀ ^ toAdd x * (s₀ ^ 3)⁻¹ = r₀ ^ (-toAdd x) := by
          calc s₀ ^ 3 * r₀ ^ toAdd x * (s₀ ^ 3)⁻¹
              = s₀ * (s₀ * (s₀ * r₀ ^ toAdd x * s₀⁻¹) * s₀⁻¹) * s₀⁻¹ := by
                  simp only [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_one, mul_inv_rev,
                    mul_assoc]
            _ = s₀ * (s₀ * r₀ ^ (-toAdd x) * s₀⁻¹) * s₀⁻¹ := by rw [hconj_zpow]
            _ = s₀ * r₀ ^ toAdd x * s₀⁻¹ := by rw [hconj_zpow, neg_neg]
            _ = r₀ ^ (-toAdd x) := hconj_zpow (toAdd x)
        have hact3 : dicyclicAction (ofAdd (3 : ZMod 4)) = invAut ℤ := by
          rw [dicyclicAction_def, toAdd_ofAdd, h3]; simp
        rw [hfR, toAdd_ofAdd, h3, hact3, invAut_apply, toAdd_inv]
        exact hs3.symm
  refine ⟨f, ⟨?_, ?_⟩, fun g ⟨hgr, hgs⟩ ↦ ?_⟩
  · simp [f, fL]
  · dsimp only [f]
    rw [SemidirectProduct.lift_inr, hfR, toAdd_ofAdd, show (1 : ZMod 4).val = 1 from by decide,
      pow_one]
  · refine MonoidHom.ext fun ⟨x, d⟩ ↦ ?_
    have hsplit : (⟨x, d⟩ : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))) =
        SemidirectProduct.inl (ofAdd 1) ^ toAdd x *
          SemidirectProduct.inr (ofAdd 1) ^ (toAdd d).val := by
      have hx1 : SemidirectProduct.inl (φ := dicyclicAction) (ofAdd 1) ^ toAdd x =
          SemidirectProduct.inl x := by
        rw [← MonoidHom.map_zpow]; congr 1; exact toAdd.injective (by simp)
      have hd1 : SemidirectProduct.inr (φ := dicyclicAction) (ofAdd 1) ^ (toAdd d).val =
          SemidirectProduct.inr d := by
        rw [← MonoidHom.map_pow]; congr 1; exact toAdd.injective (by simp)
      rw [hx1, hd1]
      ext <;> simp
    rw [hsplit, map_mul, map_zpow, map_pow, hgr, hgs, map_mul, map_zpow, map_pow]
    have hfr1 : f (SemidirectProduct.inl (ofAdd 1)) = r₀ := by simp [f, fL]
    have hfs1 : f (SemidirectProduct.inr (ofAdd 1)) = s₀ := by
      dsimp only [f]
      rw [SemidirectProduct.lift_inr, hfR, toAdd_ofAdd, show (1 : ZMod 4).val = 1 from by decide,
        pow_one]
    rw [hfr1, hfs1]

/-- Every finite `1`-free subset of
`(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))` containing an odd coset element
(`dicyclicAction x.right ≠ 1`) is subset-sequenceable under standard Lean axioms. -/
theorem isSubsetSequenceable_dicyclicSemidirect_int_of_nonempty_flip
    (S : Finset ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))))
    (h1 : (1 : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))) ∉ S)
    (hF : ∃ x ∈ S, dicyclicAction x.right ≠ 1) :
    IsSubsetSequenceable
      (S : Set ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)))) :=
  isSubsetSequenceable_semidirect_int_of_nonempty_flip dicyclicAction
    dicyclicAction_hasSignAction grahamSubsetConjectureFor_zmod_four S h1 hF

/-- Every finite `1`-free subset of
`(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))` is subset-sequenceable assuming
`AddCommGroup.KravitzProdIntSequencingHypothesis.{0}`. -/
theorem isSubsetSequenceable_dicyclicSemidirect_int
    (hNK : AddCommGroup.KravitzProdIntSequencingHypothesis.{0})
    (S : Finset ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))))
    (h1 : (1 : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))) ∉ S) :
    IsSubsetSequenceable
      (S : Set ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)))) :=
  isSubsetSequenceable_semidirect_int hNK dicyclicAction
    dicyclicAction_hasSignAction grahamSubsetConjectureFor_zmod_four S h1

/-- For `0 < m`, any finite subset `S ⊆ QuaternionGroup m \ {1}` is subset-sequenceable provided
that every prime factor of `m` exceeds `S.card ^ S.card` (assuming
`AddCommGroup.KravitzProdIntSequencingHypothesis.{0}`). -/
theorem isSubsetSequenceable_quaternionGroup_of_primeFactors_gt
    (hNK : AddCommGroup.KravitzProdIntSequencingHypothesis.{0})
    {m : ℕ} (hm_pos : 0 < m) (S : Finset (QuaternionGroup m))
    (h1 : (1 : QuaternionGroup m) ∉ S)
    (hm : ∀ p ∈ m.primeFactors, S.card ^ S.card < p) :
    IsSubsetSequenceable (S : Set (QuaternionGroup m)) := by
  obtain ⟨S', _, h1_iff, hiso⟩ := quaternionGroup_areWeakMulFreimanIso_semidirect hm_pos S hm
  have h1' : (1 : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))) ∉ S' :=
    fun hmem ↦ h1 (h1_iff.mp hmem)
  rw [← Set.ncard_coe_finset] at hiso
  exact hiso.isSubsetSequenceable_iff_pred.mpr
    (isSubsetSequenceable_dicyclicSemidirect_int hNK S' h1')

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `isAddSubsetSequenceable_zmod_of_primeFactors_gt`: the `3`-element
subset `{1, 2, 4} ⊆ ZMod 5 \ {0}` satisfies `3! / 2 = 3 < 5` and is additively sequenceable. -/
theorem isAddSubsetSequenceable_zmod_five_three_witness :
    IsAddSubsetSequenceable (({1, 2, 4} : Finset (ZMod 5)) : Set (ZMod 5)) := by
  refine isAddSubsetSequenceable_zmod_of_primeFactors_gt 5 {1, 2, 4} (by decide) fun p hp ↦ ?_
  have hp5 : p = 5 := ((Nat.Prime.dvd_iff_eq (by decide)
    (Nat.prime_of_mem_primeFactors hp).ne_one).mp (Nat.dvd_of_mem_primeFactors hp)).symm
  subst hp5
  have hcard : ({1, 2, 4} : Finset (ZMod 5)).card = 3 := by decide
  rw [hcard]
  decide

/-- Non-vacuity witness for `isSubsetSequenceable_dihedralGroup_of_primeFactors_gt`: the
`3`-element subset `{r 1, r 2, sr 0} ⊆ DihedralGroup 7 \ {1}` (mixing rotations and a
reflection) satisfies `3! = 6 < 7` and is sequenceable under standard Lean axioms. -/
theorem isSubsetSequenceable_dihedralGroup_seven_witness :
    IsSubsetSequenceable
      (({DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.sr 0} :
        Finset (DihedralGroup 7)) : Set (DihedralGroup 7)) := by
  refine isSubsetSequenceable_dihedralGroup_of_primeFactors_gt
    {DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.sr 0} (by decide) fun p hp ↦ ?_
  have hp7 : p = 7 := ((Nat.Prime.dvd_iff_eq (by decide)
    (Nat.prime_of_mem_primeFactors hp).ne_one).mp (Nat.dvd_of_mem_primeFactors hp)).symm
  subst hp7
  have hcard :
      ({DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.sr 0} :
        Finset (DihedralGroup 7)).card = 3 := by decide
  rw [hcard]
  decide

/-- Non-vacuity witness for `QuaternionGroup 29`: the `3`-element subset
`{a 1, a 2, xa 0} ⊆ QuaternionGroup 29 \ {1}` satisfies `3 ^ 3 = 27 < 29` and all hypotheses of
`isSubsetSequenceable_quaternionGroup_of_primeFactors_gt` jointly. -/
theorem isSubsetSequenceable_quaternionGroup_twentyNine_witness
    (hNK : AddCommGroup.KravitzProdIntSequencingHypothesis.{0}) :
    IsSubsetSequenceable
      (({QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.xa 0} :
        Finset (QuaternionGroup 29)) : Set (QuaternionGroup 29)) := by
  have : Fact (1 < 2 * 29) := ⟨by decide⟩
  have h1 : (1 : QuaternionGroup 29) ∉
      ({QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.xa 0} :
        Finset (QuaternionGroup 29)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, QuaternionGroup.one_def]
    rintro (h | h | h)
    · have hv := congrArg ZMod.val (QuaternionGroup.a.inj h)
      rw [ZMod.val_zero, ZMod.val_one] at hv
      exact absurd hv (by decide)
    · have hv := congrArg ZMod.val (QuaternionGroup.a.inj h)
      rw [ZMod.val_zero, ZMod.val_two_eq_two_mod] at hv
      exact absurd hv (by decide)
    · cases h
  refine isSubsetSequenceable_quaternionGroup_of_primeFactors_gt hNK (by decide)
    {QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.xa 0} h1 fun p hp ↦ ?_
  have hp29 : p = 29 := ((Nat.Prime.dvd_iff_eq (by decide)
    (Nat.prime_of_mem_primeFactors hp).ne_one).mp (Nat.dvd_of_mem_primeFactors hp)).symm
  subst hp29
  let S : Finset (QuaternionGroup 29) :=
    {QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.xa 0}
  have hle : S.card ≤ 3 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
    simp
  have hpow : S.card ^ S.card ≤ 3 ^ 3 :=
    le_trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr (by simp [S]))) hle)
      (Nat.pow_le_pow_left hle 3)
  exact lt_of_le_of_lt hpow (by decide)

/-- Unconditional non-vacuity witness in `QuaternionGroup 5`: `{a 1, xa 0}` is `1`-free and
subset-sequenceable under standard Lean axioms (`5 > 2 ^ 2`). -/
theorem isSubsetSequenceable_quaternionGroup_five_witness :
    IsSubsetSequenceable
      (({QuaternionGroup.a 1, QuaternionGroup.xa 0} :
        Finset (QuaternionGroup 5)) : Set (QuaternionGroup 5)) := by
  have : Fact (1 < 2 * 5) := ⟨by decide⟩
  have ha1 : (QuaternionGroup.a 1 : QuaternionGroup 5) ≠ 1 := by
    rw [QuaternionGroup.one_def]; intro h
    have hv := congrArg ZMod.val (QuaternionGroup.a.inj h)
    rw [ZMod.val_one, ZMod.val_zero] at hv
    exact absurd hv (by decide)
  have hxa0 : (QuaternionGroup.xa 0 : QuaternionGroup 5) ≠ 1 := by
    rw [QuaternionGroup.one_def]; intro h; cases h
  have hne : (QuaternionGroup.a 1 : QuaternionGroup 5) ≠ QuaternionGroup.xa 0 := by
    intro h; cases h
  simpa using isSubsetSequenceable_pair ha1 hxa0 hne

open scoped Matrix in
/-- Joint non-vacuity witness for `mulVec_eq_iff_cramer_of_maximal` on a rank-`2` `3 × 3`
system over `ℚ`: `M = !![1, 0, 1; 0, 1, 2; 1, 1, 3]` has maximal nonsingular top-left `2 × 2`
identity block, admits the solution `![2, 2, 1]` to `M *ᵥ x = ![3, 4, 7]`, and characterizes
solutions via Cramer's rule, yielding the concrete solution `![1, 0, 2]`. -/
theorem cramer_three_by_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 1; 0, 1, 2; 1, 1, 3]
    let b : Fin 3 → ℚ := ![3, 4, 7]
    M *ᵥ ![2, 2, 1] = b ∧ M *ᵥ ![1, 0, 2] = b ∧
      ∀ x : Fin 3 → ℚ, M *ᵥ x = b ↔ x 0 = 3 - x 2 ∧ x 1 = 4 - 2 * x 2 := by
  intro M b
  have htop :
      topLeftSubmatrix (k' := 2) M (by decide) (by decide) = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [Matrix.one_fin_two]
    ext i j
    rw [topLeftSubmatrix_apply]
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> rfl
  have hMker : M *ᵥ ![(1 : ℚ), 2, -1] = 0 := by
    refine funext
      (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_one.2 ?_⟩⟩)
    all_goals
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply]
      norm_num
  have hmax : IsMaximalNonsingularSubmatrix (k' := 2) M (by decide) (by decide) := by
    refine (isMaximalNonsingularSubmatrix_iff (k' := 2) M (by decide) (by decide)).mpr ⟨?_, ?_⟩
    · rw [htop, Matrix.det_one]
      exact one_ne_zero
    · intro rows cols
      let e : Fin 3 ≃ Fin 3 :=
        Equiv.ofBijective cols
          ((Fintype.bijective_iff_injective_and_card cols).mpr ⟨cols.injective, rfl⟩)
      let v : Fin 3 → ℚ := fun j ↦ ![(1 : ℚ), 2, -1] (cols j)
      have hc : ∀ k : Fin 3, ![(1 : ℚ), 2, -1] k ≠ 0 := by
        refine Fin.forall_fin_succ.2
          ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_one.2 ?_⟩⟩
        · simp only [Matrix.cons_val_zero]
          norm_num
        · simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
          norm_num
        · simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
          norm_num
      have hv_ne : v ≠ 0 := fun hv0 ↦ hc (cols 0) (congrFun hv0 0)
      have hmul : (M.submatrix rows cols) *ᵥ v = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply, v]
        change ∑ j : Fin 3, M (rows i) (e j) * ![(1 : ℚ), 2, -1] (e j) = 0
        rw [Equiv.sum_comp e (fun k : Fin 3 ↦ M (rows i) k * ![(1 : ℚ), 2, -1] k)]
        exact congrFun hMker (rows i)
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩
  have hsol₀ : M *ᵥ ![2, 2, 1] = b := by
    refine funext
      (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_one.2 ?_⟩⟩)
    all_goals
      simp only [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
  have hrhs0 (x : Fin 3 → ℚ) : cramerRhs (k' := 2) M b x (by decide) 0 = 3 - x 2 := by
    rw [cramerRhs_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_succ]
    split_ifs <;> try omega
    have hb0 : b (Fin.castLE (by decide) (0 : Fin 2)) = 3 := rfl
    have hm02 : M (Fin.castLE (by decide) (0 : Fin 2)) ((0 : Fin 1).succ.succ) = 1 := rfl
    have hx2 : x ((0 : Fin 1).succ.succ) = x 2 := rfl
    rw [hb0, hm02, hx2, zero_add, zero_add, one_mul]
  have hrhs1 (x : Fin 3 → ℚ) : cramerRhs (k' := 2) M b x (by decide) 1 = 4 - 2 * x 2 := by
    rw [cramerRhs_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_succ]
    split_ifs <;> try omega
    have hb1 : b (Fin.castLE (by decide) (1 : Fin 2)) = 4 := rfl
    have hm12 : M (Fin.castLE (by decide) (1 : Fin 2)) ((0 : Fin 1).succ.succ) = 2 := rfl
    have hx2 : x ((0 : Fin 1).succ.succ) = x 2 := rfl
    rw [hb1, hm12, hx2, zero_add, zero_add]
  have hiff (x : Fin 3 → ℚ) : M *ᵥ x = b ↔ x 0 = 3 - x 2 ∧ x 1 = 4 - 2 * x 2 := by
    rw [mulVec_eq_iff_cramer_of_maximal ⟨![2, 2, 1], hsol₀⟩ hmax x, Fin.forall_fin_two, htop,
      Matrix.det_one, inv_one, one_mul, one_mul, cramerMat_def, cramerMat_def, htop,
      Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.updateCol_self,
      Matrix.updateCol_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.updateCol_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      hrhs0, hrhs1, mul_one, one_mul, mul_zero, zero_mul, sub_zero]
    rfl
  have hx0 : (![(1 : ℚ), 0, 2] : Fin 3 → ℚ) 0 = 1 := rfl
  have hx1 : (![(1 : ℚ), 0, 2] : Fin 3 → ℚ) 1 = 0 := rfl
  have hx2 : (![(1 : ℚ), 0, 2] : Fin 3 → ℚ) 2 = 2 := rfl
  have hsol₁ : M *ᵥ ![1, 0, 2] = b :=
    (hiff ![1, 0, 2]).mpr ⟨by rw [hx0, hx2]; norm_num, by rw [hx1, hx2]; norm_num⟩
  exact ⟨hsol₀, hsol₁, hiff⟩

private lemma eq_prime_of_mem_primeFactors {m p : ℕ} (hm : Nat.Prime m) (hp : p ∈ m.primeFactors) :
    p = m :=
  ((Nat.Prime.dvd_iff_eq hm (Nat.prime_of_mem_primeFactors hp).ne_one).mp
    (Nat.dvd_of_mem_primeFactors hp)).symm

private lemma card_triple_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
  simp

private lemma notMem_one_dihedral_zmod7_sample :
    (1 : (Multiplicative (ZMod 7)) ⋊[dihedralSignAction 7] (Multiplicative (ZMod 2))) ∉
      ({⟨ofAdd 1, ofAdd 0⟩, ⟨ofAdd 2, ofAdd 0⟩, ⟨ofAdd 0, ofAdd 1⟩} :
        Finset ((Multiplicative (ZMod 7)) ⋊[dihedralSignAction 7]
          (Multiplicative (ZMod 2)))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, SemidirectProduct.ext_iff,
    SemidirectProduct.one_left, SemidirectProduct.one_right]
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;>
    have ht := congrArg toAdd h <;>
    simp only [toAdd_one, toAdd_ofAdd] at ht <;>
    exact absurd ht (by decide)

/-- Non-vacuity witness for `exists_areFullWeakMulFreimanIso_semidirect_int`: the mixed-coset
`3`-element subset `{⟨ofAdd 1, ofAdd 0⟩, ⟨ofAdd 2, ofAdd 0⟩, ⟨ofAdd 0, ofAdd 1⟩}` of
`(Multiplicative (ZMod 7)) ⋊[dihedralSignAction 7] (Multiplicative (ZMod 2))` (`3! = 6 < 7`) is
full weakly Freiman isomorphic to a `1`-free `3`-element subset of
`(Multiplicative ℤ) ⋊[signLift (dihedralSignAction 7) (dihedralSignAction_hasSignAction 7)]
  (Multiplicative (ZMod 2))`. -/
theorem exists_areFullWeakMulFreimanIso_dihedral_seven_witness :
    let φ := dihedralSignAction 7
    let S : Finset ((Multiplicative (ZMod 7)) ⋊[φ] (Multiplicative (ZMod 2))) :=
      {⟨ofAdd 1, ofAdd 0⟩, ⟨ofAdd 2, ofAdd 0⟩, ⟨ofAdd 0, ofAdd 1⟩}
    ∃ S' : Finset ((Multiplicative ℤ) ⋊[signLift φ (dihedralSignAction_hasSignAction 7)]
        (Multiplicative (ZMod 2))),
      (1 : _) ∉ S' ∧ S'.card = S.card ∧
        AreFullWeakMulFreimanIso
          (S : Set ((Multiplicative (ZMod 7)) ⋊[φ] (Multiplicative (ZMod 2))))
          (S' : Set ((Multiplicative ℤ) ⋊[signLift φ (dihedralSignAction_hasSignAction 7)]
            (Multiplicative (ZMod 2)))) := by
  intro φ S
  refine exists_areFullWeakMulFreimanIso_semidirect_int φ (dihedralSignAction_hasSignAction 7) S
    notMem_one_dihedral_zmod7_sample fun p hp ↦ ?_
  have hp7 := eq_prime_of_mem_primeFactors (by decide) hp
  subst hp7
  have hle : S.card ≤ 3 := card_triple_le _ _ _
  exact lt_of_le_of_lt (Nat.factorial_le hle) (by decide)

/-- Non-vacuity witness for `exists_areFullWeakAddFreimanIso_prod_int`: the `3`-element subset
`{(1, 0), (2, 1), (4, 1)} ⊆ (ZMod 5 × ZMod 2) \ {(0, 0)}` satisfies `3! / 2 = 3 < 5` and is
additively full weakly Freiman isomorphic to a `0`-free `3`-element subset of `ℤ × ZMod 2`. -/
theorem exists_areFullWeakAddFreimanIso_prod_int_witness :
    let S : Finset (ZMod 5 × ZMod 2) := {(1, 0), (2, 1), (4, 1)}
    ∃ S' : Finset (ℤ × ZMod 2),
      (0 : ℤ × ZMod 2) ∉ S' ∧ S'.card = S.card ∧
        AreFullWeakAddFreimanIso (S : Set (ZMod 5 × ZMod 2)) (S' : Set (ℤ × ZMod 2)) := by
  intro S
  refine exists_areFullWeakAddFreimanIso_prod_int S (by decide) fun p hp ↦ ?_
  have hp5 := eq_prime_of_mem_primeFactors (by decide) hp
  subst hp5
  have hcard : S.card = 3 := by
    dsimp only [S]
    decide
  rw [hcard]
  decide

/-- Unconditional mixed `Z ∪ N ∪ P ∪ F` non-vacuity witness in
`(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))`: the `5`-element `1`-free
subset `{⟨ofAdd 0, ofAdd 2⟩, ⟨ofAdd 1, ofAdd 0⟩, ⟨ofAdd (-2), ofAdd 0⟩, ⟨ofAdd 3, ofAdd 1⟩,
⟨ofAdd (-1), ofAdd 3⟩}` is subset-sequenceable under standard Lean axioms. -/
theorem isSubsetSequenceable_dicyclicSemidirect_int_witness :
    let S : Finset ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))) :=
      {⟨ofAdd 0, ofAdd 2⟩, ⟨ofAdd 1, ofAdd 0⟩, ⟨ofAdd (-2), ofAdd 0⟩, ⟨ofAdd 3, ofAdd 1⟩,
        ⟨ofAdd (-1), ofAdd 3⟩}
    IsSubsetSequenceable
      (S : Set ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)))) := by
  intro S
  have h1 : (1 : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, SemidirectProduct.ext_iff,
      SemidirectProduct.one_left, SemidirectProduct.one_right]
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
      have ht := congrArg toAdd h <;>
      simp only [toAdd_one, toAdd_ofAdd] at ht <;>
      exact absurd ht (by decide)
  refine isSubsetSequenceable_dicyclicSemidirect_int_of_nonempty_flip S h1
    ⟨⟨ofAdd 3, ofAdd 1⟩, by simp [S], ?_⟩
  change dicyclicAction (ofAdd 1) ≠ 1
  rw [dicyclicAction_ofAdd_one]
  exact invAut_int_ne_one

/-- Non-vacuity witness for `isSubsetSequenceable_semidirect_zmod_of_primeFactors_gt`: the
`3`-element subset `{⟨ofAdd 1, ofAdd 0⟩, ⟨ofAdd 2, ofAdd 0⟩, ⟨ofAdd 0, ofAdd 1⟩}` of
`(Multiplicative (ZMod 7)) ⋊[dihedralSignAction 7] (Multiplicative (ZMod 2))` (`3! = 6 < 7`)
is subset-sequenceable assuming `AddCommGroup.KravitzProdIntSequencingHypothesis.{0}`. -/
theorem isSubsetSequenceable_semidirect_zmod_seven_witness
    (hNK : AddCommGroup.KravitzProdIntSequencingHypothesis.{0}) :
    let S : Finset
        ((Multiplicative (ZMod 7)) ⋊[dihedralSignAction 7] (Multiplicative (ZMod 2))) :=
      {⟨ofAdd 1, ofAdd 0⟩, ⟨ofAdd 2, ofAdd 0⟩, ⟨ofAdd 0, ofAdd 1⟩}
    IsSubsetSequenceable
      (S : Set
        ((Multiplicative (ZMod 7)) ⋊[dihedralSignAction 7] (Multiplicative (ZMod 2)))) := by
  intro S
  refine isSubsetSequenceable_semidirect_zmod_of_primeFactors_gt hNK (dihedralSignAction 7)
    (dihedralSignAction_hasSignAction 7) grahamSubsetConjectureFor_zmod_two S
    notMem_one_dihedral_zmod7_sample fun p hp ↦ ?_
  have hp7 := eq_prime_of_mem_primeFactors (by decide) hp
  subst hp7
  have hle : S.card ≤ 3 := card_triple_le _ _ _
  exact lt_of_le_of_lt (Nat.factorial_le hle) (by decide)

/-- Unconditional non-vacuity witness for `quaternionGroup_areWeakMulFreimanIso_semidirect`:
the `3`-element subset `{a 1, a 2, xa 0} ⊆ QuaternionGroup 29` (`3 ^ 3 = 27 < 29`) is
`(S.card - 1)`-weakly Freiman isomorphic to a `3`-element subset of
`(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))` under standard Lean axioms. -/
theorem quaternionGroup_areWeakMulFreimanIso_semidirect_twentyNine_witness :
    let S : Finset (QuaternionGroup 29) :=
      {QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.xa 0}
    ∃ S' : Finset ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))),
      S'.card = S.card ∧ ((1 : _) ∈ S' ↔ (1 : QuaternionGroup 29) ∈ S) ∧
      AreWeakMulFreimanIso (S.card - 1) (S : Set (QuaternionGroup 29))
        (S' : Set ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)))) := by
  intro S
  refine quaternionGroup_areWeakMulFreimanIso_semidirect (by decide) S fun p hp ↦ ?_
  have hp29 := eq_prime_of_mem_primeFactors (by decide) hp
  subst hp29
  have hle : S.card ≤ 3 := card_triple_le _ _ _
  have hpow : S.card ^ S.card ≤ 3 ^ 3 :=
    le_trans
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr (by simp [S]))) hle)
      (Nat.pow_le_pow_left hle 3)
  exact lt_of_le_of_lt hpow (by decide)

end Papers.arxiv_2407_15785
