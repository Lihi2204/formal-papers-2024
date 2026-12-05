module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Beltrán, María José Felipe, Carmen
   Melchor, "An Arad and Fisman's theorem on products of conjugacy classes revisited",
   arXiv:2410.02393 (v1), https://arxiv.org/abs/2410.02393v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02393.Preliminaries
public import Papers.arxiv_2410_02393.Theorem31
public import Papers.arxiv_2410_02393.TheoremC

import TauCeti.Algebra.Group.ConjFinite
import TauCeti.GroupTheory.Solvable

/-!
# Products of Conjugacy Classes Satisfying $A B = A^{-1} \cup B$

This module formalizes Theorem B of *An Arad and Fisman's theorem on products of conjugacy classes
revisited* (`arXiv:2410.02393v1`), including the subgroup-closure identity, the
minimal-counterexample elimination establishing $A = B$ under standard Lean axioms, the full
solvability and $p$-nilpotency conclusion via Theorem 3.1, and the concrete non-vacuity witness on
the non-abelian group of order `21`.

## Main declarations

* `Papers.arxiv_2410_02393.theorem_B`: if $A, B$ are conjugacy classes of a finite group $G$
  with $A B = A^{-1} \cup B$ and $A \neq A^{-1}$, then $A = B$, $\langle A \rangle$ is solvable,
  and there exists a prime $p$ such that all elements of $A$ are $p$-elements and
  $\langle A \rangle$ is $p$-nilpotent.
* `Papers.arxiv_2410_02393.theorem_B_closure_eq`: equality
  $\langle A \rangle = \langle B \rangle$ whenever $A B = A^{-1} \cup B$.
* `Papers.arxiv_2410_02393.theorem_B_eq_of_mul_eq_inv_union`: proof of $A = B$ under standard
  Lean axioms when $A B = A^{-1} \cup B$ and $A \neq A^{-1}$.
* `Papers.arxiv_2410_02393.group21ClassA_theorem_B_witness`: concrete non-vacuity witness in
  `group21` (order `21`, non-abelian) at $p = 7$.

## Source correspondence

* `main.tex`:
  * Lines 95 & 301–377 (Theorem B): `theorem_B`, `theorem_B_closure_eq`,
    `theorem_B_eq_of_mul_eq_inv_union`.
  * Line 228 (`group21` witness reused for Theorem B): `group21ClassA_theorem_B_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise IsMulCommutative

namespace Papers.arxiv_2410_02393

universe u

/-! ### 1. Carrier Helpers and Equal Subgroup Closures -/

section SubgroupHelpers

private lemma carrier_nonempty {G : Type*} [Group G] (C : ConjClasses G) : C.carrier.Nonempty := by
  obtain ⟨g, rfl⟩ := C.exists_rep; exact ⟨g, ConjClasses.mem_carrier_mk⟩

private lemma carrier_one {G : Type*} [Group G] : (1 : ConjClasses G).carrier = (1 : Set G) := by
  rw [ConjClasses.one_eq_mk_one, ConjClasses.carrier_mk_one]; rfl

private lemma one_mem_carrier_iff {G : Type*} [Group G] {C : ConjClasses G} :
    (1 : G) ∈ C.carrier ↔ C = 1 := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ← ConjClasses.one_eq_mk_one, eq_comm]

private lemma conj_mem_carrier {G : Type*} [Group G] {C : ConjClasses G} {x : G}
    (hx : x ∈ C.carrier) (g : G) : g * x * g⁻¹ ∈ C.carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hx ⊢
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)).symm.trans hx

private lemma normal_closure_carrier {G : Type*} [Group G] (C : ConjClasses G) :
    (Subgroup.closure C.carrier).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩; induction hn using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (conj_mem_carrier hx g)
  | one => simp
  | mul x y _ _ ihx ihy => simpa [mul_assoc] using Subgroup.mul_mem _ ihx ihy
  | inv x _ ihx => convert Subgroup.inv_mem _ ihx using 1; group

private lemma conjClasses_map_inv {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (C : ConjClasses G) : (C.map f)⁻¹ = C⁻¹.map f := by
  obtain ⟨g, rfl⟩ := C.exists_rep
  rw [ConjClasses.map_mk, ConjClasses.inv_mk, ConjClasses.inv_mk, ConjClasses.map_mk, map_inv]

private lemma carrier_map_surjective {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) (C : ConjClasses G) : (C.map f).carrier = f '' C.carrier := by
  obtain ⟨c, rfl⟩ := C.exists_rep; rw [ConjClasses.map_mk]; ext q; constructor
  · intro hq; rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hq
    obtain ⟨u, rfl⟩ := isConj_iff.mp hq; obtain ⟨g, rfl⟩ := hf u
    exact ⟨g * c * g⁻¹, conj_mem_carrier ConjClasses.mem_carrier_mk g, by simp [map_mul, map_inv]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
    exact f.map_isConj hx

private lemma absorbs_closure_of_absorbs {G : Type*} [Group G] [Finite G]
    {A C : ConjClasses G} (habs : ∀ c ∈ C.carrier, ∀ a ∈ A.carrier, a * c ∈ A.carrier) :
    ∀ m ∈ Subgroup.closure C.carrier, ∀ a ∈ A.carrier, a * m ∈ A.carrier := by
  have habs_inv : ∀ c ∈ C.carrier, ∀ a ∈ A.carrier, a * c⁻¹ ∈ A.carrier := fun c hc a ha ↦ by
    let f : A.carrier → A.carrier := fun x ↦ ⟨(x : G) * c, habs c hc x.1 x.2⟩
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp (fun (x y : A.carrier) hxy ↦
      Subtype.ext (mul_right_cancel (congrArg Subtype.val hxy)) : Function.Injective f)) ⟨a, ha⟩
    rw [mul_inv_eq_of_eq_mul (congrArg Subtype.val hx).symm]; exact x.2
  suffices hind : ∀ m ∈ Subgroup.closure C.carrier,
      (∀ a ∈ A.carrier, a * m ∈ A.carrier) ∧ (∀ a ∈ A.carrier, a * m⁻¹ ∈ A.carrier) from
    fun m hm ↦ (hind m hm).1
  intro m hm; induction hm using Subgroup.closure_induction with
  | mem c hc => exact ⟨habs c hc, habs_inv c hc⟩
  | one => simp
  | mul x y _ _ ihx ihy =>
    exact ⟨fun a ha ↦ by rw [← mul_assoc]; exact ihy.1 (a * x) (ihx.1 a ha),
      fun a ha ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ihx.2 (a * y⁻¹) (ihy.2 a ha)⟩
  | inv x _ ihx => exact ⟨ihx.2, fun a ha ↦ by simpa using ihx.1 a ha⟩

/-- Any two conjugacy classes $A, B$ of a group $G$ satisfying $A B = A^{-1} \cup B$ generate the
same normal subgroup $\langle A \rangle = \langle B \rangle$. -/
theorem theorem_B_closure_eq {G : Type*} [Group G] (A B : ConjClasses G)
    (h : A.carrier * B.carrier = A⁻¹.carrier ∪ B.carrier) :
    Subgroup.closure A.carrier = Subgroup.closure B.carrier := by
  have hnormA := normal_closure_carrier A; have hnormB := normal_closure_carrier B
  obtain ⟨a₀, ha₀⟩ := carrier_nonempty A
  have ha₀_inv : a₀⁻¹ ∈ A⁻¹.carrier := by simpa [ConjClasses.mem_carrier_inv_iff] using ha₀
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Set.mem_mul.mp (h.symm ▸ Set.mem_union_left _ ha₀_inv)
  have hb₁_mem : b₁ ∈ Subgroup.closure A.carrier := by
    rw [eq_inv_mul_of_mul_eq hab₁]; exact Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.subset_closure ha₁))
      (Subgroup.inv_mem _ (Subgroup.subset_closure ha₀))
  have hle_A : Subgroup.closure B.carrier ≤ Subgroup.closure A.carrier := by
    rw [Subgroup.closure_le]; intro b hb
    obtain ⟨g, rfl⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hb₁).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hb).symm)
    exact hnormA.conj_mem b₁ hb₁_mem g
  obtain ⟨b₀, hb₀⟩ := carrier_nonempty B
  obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := Set.mem_mul.mp (h.symm ▸ Set.mem_union_right _ hb₀)
  have ha₂_mem : a₂ ∈ Subgroup.closure B.carrier := by
    rw [eq_mul_inv_of_mul_eq hab₂]; exact Subgroup.mul_mem _ (Subgroup.subset_closure hb₀)
      (Subgroup.inv_mem _ (Subgroup.subset_closure hb₂))
  have hle_B : Subgroup.closure A.carrier ≤ Subgroup.closure B.carrier := by
    rw [Subgroup.closure_le]; intro a ha
    obtain ⟨g, rfl⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp ha₂).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp ha).symm)
    exact hnormB.conj_mem a₂ ha₂_mem g
  exact le_antisymm hle_B hle_A

end SubgroupHelpers

/-! ### 2. Minimal Counterexample Elimination (`A = B`) -/

section TheoremBEq

private lemma descent_contradiction {H : Type u} [Group H] [Finite H]
    (hih : ∀ (m : ℕ), m < Nat.card H → ∀ {H' : Type u} [Group H'] [Finite H'],
      Nat.card H' = m → ∀ (D₁' D₂' : ConjClasses H'),
        D₁'.carrier * D₂'.carrier = D₁'⁻¹.carrier ∪ D₂'.carrier → D₁' ≠ D₁'⁻¹ → D₁' = D₂')
    {D₁ D₂ C : ConjClasses H}
    (hD : D₁.carrier * D₂.carrier = D₁⁻¹.carrier ∪ D₂.carrier)
    (hA : D₁ ≠ D₁⁻¹) (hne : D₁ ≠ D₂) (hC1 : C ≠ 1)
    (habs : ∀ c ∈ C.carrier, ∀ a ∈ D₁.carrier, a * c ∈ D₁.carrier) : False := by
  let M : Subgroup H := Subgroup.closure C.carrier
  have hM_norm : M.Normal := normal_closure_carrier C
  have hM_ne_bot : M ≠ ⊥ := by
    obtain ⟨c, hc⟩ := carrier_nonempty C
    have hc1 : c ≠ 1 := by rintro rfl; exact hC1 (one_mem_carrier_iff.mp hc)
    intro hbot; exact hc1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure hc))
  have hM_abs := absorbs_closure_of_absorbs habs
  let q := QuotientGroup.mk' M; let D₁bar := D₁.map q; let D₂bar := D₂.map q
  have hD₁bar_car := carrier_map_surjective (QuotientGroup.mk'_surjective M) D₁
  have hD₂bar_car := carrier_map_surjective (QuotientGroup.mk'_surjective M) D₂
  have hD₁ibar_car : (D₁.map q)⁻¹.carrier = q '' D₁⁻¹.carrier := by
    rw [conjClasses_map_inv]; exact carrier_map_surjective (QuotientGroup.mk'_surjective M) D₁⁻¹
  have hD_bar : D₁bar.carrier * D₂bar.carrier = D₁bar⁻¹.carrier ∪ D₂bar.carrier := by
    rw [hD₁bar_car, hD₂bar_car, hD₁ibar_car, ← Set.image_mul, hD, Set.image_union]
  have hbar_ne_inv : D₁bar ≠ D₁bar⁻¹ := fun heq ↦ by
    obtain ⟨a, ha⟩ := carrier_nonempty D₁
    have hmem : q a ∈ D₁bar⁻¹.carrier := by rw [← heq, hD₁bar_car]; exact Set.mem_image_of_mem q ha
    rw [hD₁ibar_car] at hmem; obtain ⟨b, hb, hba⟩ := hmem
    have hab_M : a⁻¹ * b ∈ M := (QuotientGroup.eq_one_iff (a⁻¹ * b)).mp
      (by change q (a⁻¹ * b) = 1; rw [map_mul, map_inv, hba, inv_mul_cancel])
    exact hA ((ConjClasses.mem_carrier_iff_mk_eq.mp (by simpa using hM_abs _ hab_M a ha)).symm.trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hb))
  have hcard_lt : Nat.card (H ⧸ M) < Nat.card H := by
    rw [← M.index_mul_card, M.index_eq_card]
    exact lt_mul_of_one_lt_right Nat.card_pos (M.one_lt_card_iff_ne_bot.mpr hM_ne_bot)
  have heq_bar := hih (Nat.card (H ⧸ M)) hcard_lt rfl D₁bar D₂bar hD_bar hbar_ne_inv
  obtain ⟨b, hb⟩ := carrier_nonempty D₂
  have hmem : q b ∈ D₁bar.carrier := by rw [heq_bar, hD₂bar_car]; exact Set.mem_image_of_mem q hb
  rw [hD₁bar_car] at hmem; obtain ⟨a, ha, hab⟩ := hmem
  have hab_M : a⁻¹ * b ∈ M := (QuotientGroup.eq_one_iff (a⁻¹ * b)).mp
    (by change q (a⁻¹ * b) = 1; rw [map_mul, map_inv, hab, inv_mul_cancel])
  exact hne ((ConjClasses.mem_carrier_iff_mk_eq.mp (by simpa using hM_abs _ hab_M a ha)).symm.trans
    (ConjClasses.mem_carrier_iff_mk_eq.mp hb))

private lemma classSum_comm {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (C₁ C₂ : ConjClasses G) : TauCeti.classSum ℚ C₁ * TauCeti.classSum ℚ C₂ =
      TauCeti.classSum ℚ C₂ * TauCeti.classSum ℚ C₁ :=
  Subalgebra.mem_center_iff.mp (TauCeti.classSum_mem_center ℚ C₂) (TauCeti.classSum ℚ C₁)

private lemma classSum_sum_mem_center {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (s : Finset (ConjClasses G)) (f : ConjClasses G → ℚ) :
    (∑ C ∈ s, f C • TauCeti.classSum ℚ C) ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ G) :=
  Subalgebra.sum_mem _ fun C _ ↦ Subalgebra.smul_mem _ (TauCeti.classSum_mem_center ℚ C) _

private lemma pairing_eq_one_self {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (C : ConjClasses G) : classSumPairing (TauCeti.classSum ℚ C) C = 1 := by
  rw [classSumPairing_classSum, ite_eq_left rfl]

private lemma pairing_eq_zero_of_ne {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {C D : ConjClasses G} (h : C ≠ D) : classSumPairing (TauCeti.classSum ℚ C) D = 0 := by
  rw [classSumPairing_classSum, ite_eq_right h]

private lemma pairing_one_eq_zero {G : Type*} [Group G] [Finite G]
    {D : ConjClasses G} (h : D ≠ 1) : classSumPairing (1 : MonoidAlgebra ℚ G) D = 0 := by
  classical
  let hfin : Fintype G := Fintype.ofFinite G
  rw [classSumPairing_one, ite_eq_right h]

private def Pair4 {H : Type u} [Group H] (K₁ K₁i K₂ : MonoidAlgebra ℚ H)
    (E : ConjClasses H) (c0 c1 c1i c2 : ℚ) : Prop :=
  classSumPairing (1 : MonoidAlgebra ℚ H) E = c0 ∧ classSumPairing K₁ E = c1 ∧
    classSumPairing K₁i E = c1i ∧ classSumPairing K₂ E = c2

private def Pair5 {H : Type u} [Group H] (K₁ K₁i K₂ K₂i : MonoidAlgebra ℚ H)
    (E : ConjClasses H) (c0 c1 c1i c2 c2i : ℚ) : Prop :=
  classSumPairing (1 : MonoidAlgebra ℚ H) E = c0 ∧ classSumPairing K₁ E = c1 ∧
    classSumPairing K₁i E = c1i ∧ classSumPairing K₂ E = c2 ∧ classSumPairing K₂i E = c2i

private lemma case1_hE2_eq {H : Type u} [Group H] (K₁ K₁i K₂ L : MonoidAlgebra ℚ H)
    (q₁ q₂ n₁ n₂ s : ℚ)
    (hK12 : K₁ * K₂ = n₁ • K₁i + n₂ • K₂) (hK1i2 : K₁i * K₂ = n₁ • K₁ + n₂ • K₂)
    (hK2_sq : K₂ * K₂ = q₂ • (1 : MonoidAlgebra ℚ H) +
      (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i + s • K₂ + L) :
    q₂ • K₁ + (n₂ * q₂ / q₁) • (K₁ * K₁) + (n₂ * q₂ / q₁) • (K₁ * K₁i) +
      s • (K₁ * K₂) + K₁ * L = n₁ • (n₁ • K₁ + n₂ • K₂) + n₂ • (K₂ * K₂) := by
  calc q₂ • K₁ + (n₂ * q₂ / q₁) • (K₁ * K₁) + (n₂ * q₂ / q₁) • (K₁ * K₁i) + s • (K₁ * K₂) + K₁ * L
      = K₁ * (q₂ • (1 : MonoidAlgebra ℚ H) + (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i +
          s • K₂ + L) := by
          rw [mul_add, mul_add, mul_add, mul_add, Algebra.mul_smul_comm, mul_one,
            Algebra.mul_smul_comm, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
    _ = n₁ • (n₁ • K₁ + n₂ • K₂) + n₂ • (K₂ * K₂) := by
          rw [← hK2_sq, ← mul_assoc, hK12, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            hK1i2]

private lemma case1_algebra {H : Type u} [Group H] [Finite H] (D₁ D₁i : ConjClasses H)
    (K₁ K₁i K₂ M₁₁ M₁₁' N₁ L : MonoidAlgebra ℚ H) (q₁ q₂ n₁ n₂ j₁ d₁ s : ℚ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hd₁ : 0 ≤ d₁) (hs : 0 ≤ s)
    (hK12 : K₁ * K₂ = n₁ • K₁i + n₂ • K₂) (hK1i2 : K₁i * K₂ = n₁ • K₁ + n₂ • K₂)
    (hK2_K1i : K₂ * K₁i = K₁i * K₂)
    (hK1_sq : K₁ * K₁ = j₁ • K₁ + d₁ • K₁i + (n₁ * q₁ / q₂) • K₂ + M₁₁)
    (hK1i_sq : K₁i * K₁i = d₁ • K₁ + j₁ • K₁i + (n₁ * q₁ / q₂) • K₂ + M₁₁')
    (hK1_K1i : K₁ * K₁i = q₁ • (1 : MonoidAlgebra ℚ H) + j₁ • K₁ + j₁ • K₁i + N₁)
    (hK2_sq : K₂ * K₂ = q₂ • (1 : MonoidAlgebra ℚ H) +
      (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i + s • K₂ + L)
    (hpD₁ : Pair4 K₁ K₁i K₂ D₁ 0 1 0 0)
    (hD₁_rem : classSumPairing M₁₁ D₁ = 0 ∧ classSumPairing M₁₁' D₁ = 0)
    (hpD₁i : Pair4 K₁ K₁i K₂ D₁i 0 0 1 0)
    (hD₁i_rem : classSumPairing M₁₁ D₁i = 0 ∧ classSumPairing N₁ D₁i = 0 ∧
      classSumPairing L D₁i = 0) (hD₁i_K1L_nn : 0 ≤ classSumPairing (K₁ * L) D₁i) :
    j₁ = n₂ ∧ d₁ = 0 ∧ s = 0 ∧ classSumPairing (K₁ * L) D₁i = 0 := by
  have h1 : n₁ • (d₁ • K₁ + j₁ • K₁i + (n₁ * q₁ / q₂) • K₂ + M₁₁') + n₂ • (n₁ • K₁ + n₂ • K₂) =
      n₁ • (j₁ • K₁ + d₁ • K₁i + (n₁ * q₁ / q₂) • K₂ + M₁₁) + n₂ • (n₁ • K₁i + n₂ • K₂) := by
    calc n₁ • (d₁ • K₁ + j₁ • K₁i + (n₁ * q₁ / q₂) • K₂ + M₁₁') + n₂ • (n₁ • K₁ + n₂ • K₂)
        = (n₁ • K₁i + n₂ • K₂) * K₁i := by
            rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hK1i_sq, hK2_K1i, hK1i2]
      _ = n₁ • (j₁ • K₁ + d₁ • K₁i + (n₁ * q₁ / q₂) • K₂ + M₁₁) + n₂ • (n₁ • K₁i + n₂ • K₂) := by
            rw [← hK12, mul_assoc, hK2_K1i, hK1i2, mul_add, Algebra.mul_smul_comm,
              Algebra.mul_smul_comm, hK1_sq, hK12]
  have hp1 := congrArg (fun z ↦ classSumPairing z D₁) h1
  simp only [classSumPairing_add, classSumPairing_smul, hpD₁.2.1, hpD₁.2.2.1, hpD₁.2.2.2,
    hD₁_rem.1, hD₁_rem.2, mul_one, mul_zero, add_zero] at hp1
  have hj₁_eq : j₁ = d₁ + n₂ := mul_left_cancel₀ hn₁.ne' (by linarith only [hp1])
  have hp2 := congrArg (fun z ↦ classSumPairing z D₁i)
    (case1_hE2_eq K₁ K₁i K₂ L q₁ q₂ n₁ n₂ s hK12 hK1i2 hK2_sq)
  rw [hK1_sq, hK1_K1i, hK12, hK2_sq] at hp2
  simp only [classSumPairing_add, classSumPairing_smul, hpD₁i.1, hpD₁i.2.1, hpD₁i.2.2.1,
    hpD₁i.2.2.2, hD₁i_rem.1, hD₁i_rem.2.1, hD₁i_rem.2.2, mul_one, mul_zero, add_zero,
    zero_add] at hp2
  set w := n₂ * q₂ / q₁; have hw_pos : 0 < w := div_pos (mul_pos hn₂ hq₂) hq₁
  rw [hj₁_eq] at hp2
  have hp2' : 2 * (w * d₁) + s * n₁ + classSumPairing (K₁ * L) D₁i = 0 := by linarith only [hp2]
  have hwd0 : w * d₁ = 0 :=
    by linarith only [hp2', mul_nonneg hw_pos.le hd₁, mul_nonneg hs hn₁.le, hD₁i_K1L_nn]
  have hsn0 : s * n₁ = 0 :=
    by linarith only [hp2', mul_nonneg hw_pos.le hd₁, mul_nonneg hs hn₁.le, hD₁i_K1L_nn]
  exact ⟨by rw [hj₁_eq, (mul_eq_zero.mp hwd0).resolve_left hw_pos.ne', zero_add],
    (mul_eq_zero.mp hwd0).resolve_left hw_pos.ne',
    (mul_eq_zero.mp hsn0).resolve_right hn₁.ne', by linarith only [hp2', hwd0, hsn0]⟩

private lemma case1_outside {H : Type u} [Group H] [Finite H] (C : ConjClasses H)
    (K₁ K₁i K₂ M₁₁ N₁ L : MonoidAlgebra ℚ H) (q₁ q₂ n₁ n₂ : ℚ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hK12 : K₁ * K₂ = n₁ • K₁i + n₂ • K₂) (hK1i2 : K₁i * K₂ = n₁ • K₁ + n₂ • K₂)
    (hK1_sq : K₁ * K₁ = n₂ • K₁ + (n₁ * q₁ / q₂) • K₂ + M₁₁)
    (hK1_K1i : K₁ * K₁i = q₁ • (1 : MonoidAlgebra ℚ H) + n₂ • K₁ + n₂ • K₁i + N₁)
    (hK2_sq : K₂ * K₂ = q₂ • (1 : MonoidAlgebra ℚ H) +
      (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i + L)
    (hpC : Pair4 K₁ K₁i K₂ C 0 0 0 0) (hM11_nn : 0 ≤ classSumPairing M₁₁ C)
    (hM11K2_nn : 0 ≤ classSumPairing (M₁₁ * K₂) C) (hK1L_nn : 0 ≤ classSumPairing (K₁ * L) C) :
    classSumPairing (K₁ * L) C = 0 := by
  have hE1 : n₁ • (K₁ * K₁i) + n₂ • (K₁ * K₂) =
      n₂ • (K₁ * K₂) + (n₁ * q₁ / q₂) • (K₂ * K₂) + M₁₁ * K₂ := by
    calc n₁ • (K₁ * K₁i) + n₂ • (K₁ * K₂) = K₁ * (n₁ • K₁i + n₂ • K₂) := by
            rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
      _ = n₂ • (K₁ * K₂) + (n₁ * q₁ / q₂) • (K₂ * K₂) + M₁₁ * K₂ := by
            rw [← hK12, ← mul_assoc, hK1_sq, add_mul, add_mul, Algebra.smul_mul_assoc,
              Algebra.smul_mul_assoc]
  have hp1 := congrArg (fun z ↦ classSumPairing z C) hE1
  rw [hK1_K1i, hK12, hK2_sq] at hp1
  simp only [classSumPairing_add, classSumPairing_smul, hpC.1, hpC.2.1, hpC.2.2.1, hpC.2.2.2,
    mul_zero, add_zero, zero_add] at hp1
  have hK2' : K₂ * K₂ = q₂ • (1 : MonoidAlgebra ℚ H) +
      (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i + 0 • K₂ + L := by simpa using hK2_sq
  have hp2 := congrArg (fun z ↦ classSumPairing z C)
    (case1_hE2_eq K₁ K₁i K₂ L q₁ q₂ n₁ n₂ 0 hK12 hK1i2 hK2')
  rw [hK1_sq, hK1_K1i, hK2_sq] at hp2
  simp only [classSumPairing_add, classSumPairing_smul, hpC.1, hpC.2.1, hpC.2.2.1, hpC.2.2.2,
    mul_zero, add_zero, zero_add] at hp2
  have hsubst : (n₂ * q₂ / q₁) * classSumPairing N₁ C =
      n₂ * classSumPairing L C + (n₂ * q₂ / (n₁ * q₁)) * classSumPairing (M₁₁ * K₂) C := by
    have hmul := congrArg (fun t : ℚ ↦ (n₂ * q₂ / (n₁ * q₁)) * t) hp1
    have hc1 : (n₂ * q₂ / (n₁ * q₁)) * n₁ = n₂ * q₂ / q₁ := by field_simp [hn₁.ne', hq₁.ne']
    have hc2 : (n₂ * q₂ / (n₁ * q₁)) * (n₁ * q₁ / q₂) = n₂ := by
      field_simp [hn₁.ne', hq₁.ne', hq₂.ne']
    rw [mul_add, ← mul_assoc, hc1, ← mul_assoc, hc2] at hmul; exact hmul
  rw [hsubst] at hp2
  have hw1 : 0 < n₂ * q₂ / q₁ := div_pos (mul_pos hn₂ hq₂) hq₁
  have hw2 : 0 < n₂ * q₂ / (n₁ * q₁) := div_pos (mul_pos hn₂ hq₂) (mul_pos hn₁ hq₁)
  linarith only [hp2, mul_nonneg hw1.le hM11_nn, mul_nonneg hw2.le hM11K2_nn, hK1L_nn]

private lemma theorem_B_case1_contradiction {H : Type u} [Group H] [Finite H]
    (hih : ∀ (m : ℕ), m < Nat.card H → ∀ {H' : Type u} [Group H'] [Finite H'],
      Nat.card H' = m → ∀ (D₁' D₂' : ConjClasses H'),
        D₁'.carrier * D₂'.carrier = D₁'⁻¹.carrier ∪ D₂'.carrier → D₁' ≠ D₁'⁻¹ → D₁' = D₂')
    {D₁ D₂ : ConjClasses H} (hD : D₁.carrier * D₂.carrier = D₁⁻¹.carrier ∪ D₂.carrier)
    (hA : D₁ ≠ D₁⁻¹) (hne : D₁ ≠ D₂)
    (hD₁1 : D₁ ≠ 1) (hD₁i1 : D₁⁻¹ ≠ 1) (hD₂1 : D₂ ≠ 1) (hD₂_ne_D₁i : D₂ ≠ D₁⁻¹)
    (hD₂_real : D₂ = D₂⁻¹) : False := by
  classical
  let hfin : Fintype H := Fintype.ofFinite H
  let K₁ := TauCeti.classSum ℚ D₁; let K₁i := TauCeti.classSum ℚ D₁⁻¹
  let K₂ := TauCeti.classSum ℚ D₂
  let q₁ : ℚ := Nat.card D₁.carrier; let q₂ : ℚ := Nat.card D₂.carrier
  have hq₁_pos : 0 < q₁ := Nat.cast_pos.mpr (ConjClasses.card_carrier_pos D₁)
  have hq₂_pos : 0 < q₂ := Nat.cast_pos.mpr (ConjClasses.card_carrier_pos D₂)
  let n₁ := TauCeti.structureConstant D₁ D₂ D₁⁻¹; let n₂ := TauCeti.structureConstant D₁ D₂ D₂
  have hn₁_pos : 0 < (n₁ : ℚ) :=
    Nat.cast_pos.mpr (structureConstant_pos_iff_subset.mpr (hD ▸ Set.subset_union_left))
  have hn₂_pos : 0 < (n₂ : ℚ) :=
    Nat.cast_pos.mpr (structureConstant_pos_iff_subset.mpr (hD ▸ Set.subset_union_right))
  have hvan12 := structureConstant_eq_zero_of_subset_two hD
  have hK12 : K₁ * K₂ = (n₁ : ℚ) • K₁i + (n₂ : ℚ) • K₂ := classSum_mul_eq_two hD hD₂_ne_D₁i.symm
  have hK1i2 : K₁i * K₂ = (n₁ : ℚ) • K₁ + (n₂ : ℚ) • K₂ := by
    have hvan1i2 : ∀ C ∉ ({D₁, D₂} : Finset (ConjClasses H)),
        TauCeti.structureConstant D₁⁻¹ D₂ C = 0 := fun C hC ↦ by
      rw [show TauCeti.structureConstant D₁⁻¹ D₂ C = TauCeti.structureConstant D₁ D₂ C⁻¹ from
        by simpa [← hD₂_real, inv_inv] using structureConstant_inv D₁ D₂ C⁻¹]
      refine hvan12 C⁻¹ fun hmem ↦ hC ?_
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (by rw [← inv_inv C, h1, inv_inv]))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (by rw [← inv_inv C, Finset.mem_singleton.mp h2, ← hD₂_real]))
    dsimp [K₁i, K₂, K₁]; rw [classSum_mul_decomp_outside_zero hvan1i2, Finset.sum_pair hne]
    rw [show TauCeti.structureConstant D₁⁻¹ D₂ D₁ = n₁ from
      by simpa [← hD₂_real, inv_inv] using structureConstant_inv D₁ D₂ D₁⁻¹]
    rw [show TauCeti.structureConstant D₁⁻¹ D₂ D₂ = n₂ from
      by simpa [← hD₂_real] using structureConstant_inv D₁ D₂ D₂]
  let S₀ : Finset (ConjClasses H) := {1, D₁, D₁⁻¹, D₂}
  have h1_not : (1 : ConjClasses H) ∉ ({D₁, D₁⁻¹, D₂} : Finset (ConjClasses H)) := by
    simp [hD₁1.symm, hD₁i1.symm, hD₂1.symm]
  have hD₁_not : D₁ ∉ ({D₁⁻¹, D₂} : Finset (ConjClasses H)) := by simp [hA, hne]
  let j₁ : ℚ := TauCeti.structureConstant D₁ D₁ D₁
  let d₁ : ℚ := TauCeti.structureConstant D₁ D₁ D₁⁻¹
  let s : ℚ := TauCeti.structureConstant D₂ D₂ D₂
  let M₁₁ : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₁ D₁ C : ℚ) • TauCeti.classSum ℚ C
  let M₁₁' : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₁⁻¹ D₁⁻¹ C : ℚ) • TauCeti.classSum ℚ C
  let N₁ : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₁ D₁⁻¹ C : ℚ) • TauCeti.classSum ℚ C
  let L : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₂ D₂ C : ℚ) • TauCeti.classSum ℚ C
  have hK1_sq : K₁ * K₁ = j₁ • K₁ + d₁ • K₁i + ((n₁ : ℚ) * q₁ / q₂) • K₂ + M₁₁ := by
    have hc2 : (TauCeti.structureConstant D₁ D₁ D₂ : ℚ) = (n₁ : ℚ) * q₁ / q₂ := by
      rw [structureConstant_cast_eq_div, ← hD₂_real]
    dsimp [K₁, K₁i, K₂, j₁, d₁, M₁₁, S₀]
    rw [classSum_mul_decomp_4 D₁ D₁ D₁ D₁⁻¹ D₂ h1_not hD₁_not hD₂_ne_D₁i.symm,
      structureConstant_one_right, ite_eq_right hA, Nat.cast_zero, zero_smul, zero_add, hc2]
  have hK1i_sq : K₁i * K₁i = d₁ • K₁ + j₁ • K₁i + ((n₁ : ℚ) * q₁ / q₂) • K₂ + M₁₁' := by
    have hcD₁ : TauCeti.structureConstant D₁⁻¹ D₁⁻¹ D₁ = TauCeti.structureConstant D₁ D₁ D₁⁻¹ := by
      simpa [inv_inv] using structureConstant_inv D₁ D₁ D₁⁻¹
    have hcD₂ : (TauCeti.structureConstant D₁⁻¹ D₁⁻¹ D₂ : ℚ) = (n₁ : ℚ) * q₁ / q₂ := by
      rw [show TauCeti.structureConstant D₁⁻¹ D₁⁻¹ D₂ = TauCeti.structureConstant D₁ D₁ D₂ from
        by simpa [← hD₂_real] using structureConstant_inv D₁ D₁ D₂,
        structureConstant_cast_eq_div, ← hD₂_real]
    dsimp [K₁, K₁i, K₂, d₁, j₁, M₁₁', S₀]
    rw [classSum_mul_decomp_4 D₁⁻¹ D₁⁻¹ D₁ D₁⁻¹ D₂ h1_not hD₁_not hD₂_ne_D₁i.symm,
      structureConstant_one_right, inv_inv, ite_eq_right hA.symm, hcD₁,
      structureConstant_inv D₁ D₁ D₁, hcD₂, Nat.cast_zero, zero_smul, zero_add]
  obtain ⟨hcD₁_self, hcD₁i_self⟩ := structureConstant_self_inv_self D₁
  have hK1_K1i : K₁ * K₁i = q₁ • (1 : MonoidAlgebra ℚ H) + j₁ • K₁ + j₁ • K₁i + N₁ := by
    have hc1 : (TauCeti.structureConstant D₁ D₁⁻¹ 1 : ℚ) = q₁ := by
      exact_mod_cast (by rw [structureConstant_one_right, ite_eq_left (inv_inv D₁).symm])
    have hcD₂ : TauCeti.structureConstant D₁ D₁⁻¹ D₂ = 0 := by
      have h0 := structureConstant_cast_eq_div D₁ D₁⁻¹ D₂
      rw [inv_inv, ConjClasses.card_carrier_inv] at h0
      have h0' : TauCeti.structureConstant D₁ D₂⁻¹ D₁ = 0 := by
        rw [← hD₂_real]; exact hvan12 D₁ (by simp [hA, hne])
      rw [h0', Nat.cast_zero, zero_mul, zero_div] at h0; exact Nat.cast_eq_zero.mp h0
    dsimp [K₁, K₁i, j₁, N₁, S₀]
    rw [classSum_mul_decomp_4 D₁ D₁⁻¹ D₁ D₁⁻¹ D₂ h1_not hD₁_not hD₂_ne_D₁i.symm,
      hc1, hcD₁_self, hcD₁i_self, hcD₂, Nat.cast_zero, zero_smul, add_zero]
  have hD₂D₂D₁ : (TauCeti.structureConstant D₂ D₂ D₁ : ℚ) = (n₂ : ℚ) * q₂ / q₁ := by
    have hrec := structureConstant_cast_eq_div D₂ D₂ D₁
    rw [← hD₂_real, TauCeti.structureConstant_comm D₂ D₁⁻¹ D₂, show
      TauCeti.structureConstant D₁⁻¹ D₂ D₂ = n₂ from
        by simpa [← hD₂_real] using structureConstant_inv D₁ D₂ D₂] at hrec; exact hrec
  have hD₂D₂D₁i : (TauCeti.structureConstant D₂ D₂ D₁⁻¹ : ℚ) = (n₂ : ℚ) * q₂ / q₁ := by
    have hrec := structureConstant_cast_eq_div D₂ D₂ D₁⁻¹
    rwa [inv_inv, ← hD₂_real, TauCeti.structureConstant_comm D₂ D₁ D₂,
      ConjClasses.card_carrier_inv] at hrec
  have hK2_sq : K₂ * K₂ = q₂ • (1 : MonoidAlgebra ℚ H) +
      ((n₂ : ℚ) * q₂ / q₁) • K₁ + ((n₂ : ℚ) * q₂ / q₁) • K₁i + s • K₂ + L := by
    have hc1 : (TauCeti.structureConstant D₂ D₂ 1 : ℚ) = q₂ := by
      exact_mod_cast (by rw [structureConstant_one_right, ite_eq_left hD₂_real])
    dsimp [K₁, K₁i, K₂, s, L, S₀]
    rw [classSum_mul_decomp_4 D₂ D₂ D₁ D₁⁻¹ D₂ h1_not hD₁_not hD₂_ne_D₁i.symm,
      hc1, hD₂D₂D₁, hD₂D₂D₁i]
  have h1_mem : (1 : ConjClasses H) ∈ S₀ := by simp [S₀]
  have hD₁_mem : D₁ ∈ S₀ := by simp [S₀]
  have hD₁i_mem : D₁⁻¹ ∈ S₀ := by simp [S₀]
  have hD₂_mem : D₂ ∈ S₀ := by simp [S₀]
  obtain ⟨hj₁_eq, hd₁_zero, hs_zero, hK1L_D₁i⟩ := case1_algebra D₁ D₁⁻¹ K₁ K₁i K₂ M₁₁ M₁₁' N₁ L
    q₁ q₂ n₁ n₂ j₁ d₁ s hq₁_pos hq₂_pos hn₁_pos hn₂_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hK12 hK1i2 (classSum_comm D₂ D₁⁻¹) hK1_sq hK1i_sq hK1_K1i hK2_sq
    ⟨pairing_one_eq_zero hD₁1, pairing_eq_one_self D₁, pairing_eq_zero_of_ne hA.symm,
      pairing_eq_zero_of_ne hne.symm⟩
    ⟨pairing_sdiff_eq_zero S₀ _ hD₁_mem, pairing_sdiff_eq_zero S₀ _ hD₁_mem⟩
    ⟨pairing_one_eq_zero hD₁i1, pairing_eq_zero_of_ne hA, pairing_eq_one_self D₁⁻¹,
      pairing_eq_zero_of_ne hD₂_ne_D₁i⟩
    ⟨pairing_sdiff_eq_zero S₀ _ hD₁i_mem, pairing_sdiff_eq_zero S₀ _ hD₁i_mem,
      pairing_sdiff_eq_zero S₀ _ hD₁i_mem⟩
    (classSumPairing_mul_sum_nonneg D₁ (Finset.univ \ S₀) (TauCeti.structureConstant D₂ D₂) D₁⁻¹)
  have hK1L_1 : classSumPairing (K₁ * L) 1 = 0 :=
    classSumPairing_mul_sum_one_eq_zero _ (by simp [S₀])
  have hK1L_D₂ : classSumPairing (K₁ * L) D₂ = 0 := by
    rw [classSumPairing_mul_sum_eq]; refine Finset.sum_eq_zero fun C hC ↦ ?_
    have hCi_not : C⁻¹ ∉ ({D₁⁻¹, D₂} : Finset (ConjClasses H)) := fun hmem ↦ by
      have hnot := (Finset.mem_sdiff.mp hC).2
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact hnot (by rw [← inv_inv C, h1, inv_inv]; exact hD₁_mem)
      · exact hnot (by rw [← inv_inv C, Finset.mem_singleton.mp h2, ← hD₂_real]; exact hD₂_mem)
    have hsc0 : (TauCeti.structureConstant D₁ C D₂ : ℚ) = 0 := by
      rw [structureConstant_cast_eq_div, ← hD₂_real, hvan12 C⁻¹ hCi_not, Nat.cast_zero,
        zero_mul, zero_div]
    rw [hsc0, mul_zero]
  have hK1_sq' : K₁ * K₁ = (n₂ : ℚ) • K₁ + ((n₁ : ℚ) * q₁ / q₂) • K₂ + M₁₁ :=
    by rw [hK1_sq, hj₁_eq, hd₁_zero, zero_smul, add_zero]
  have hK1_K1i' : K₁ * K₁i = q₁ • (1 : MonoidAlgebra ℚ H) +
      (n₂ : ℚ) • K₁ + (n₂ : ℚ) • K₁i + N₁ := by rw [hK1_K1i, hj₁_eq]
  have hK2_sq' : K₂ * K₂ = q₂ • (1 : MonoidAlgebra ℚ H) +
      ((n₂ : ℚ) * q₂ / q₁) • K₁ + ((n₂ : ℚ) * q₂ / q₁) • K₁i + L :=
    by rw [hK2_sq, hs_zero, zero_smul, add_zero]
  have hK1L_out : ∀ C : ConjClasses H, C ∉ S₀ → classSumPairing (K₁ * L) C = 0 := fun C hC ↦
    case1_outside C K₁ K₁i K₂ M₁₁ N₁ L q₁ q₂ n₁ n₂ hq₁_pos hq₂_pos hn₁_pos hn₂_pos hK12 hK1i2
      hK1_sq' hK1_K1i' hK2_sq'
      ⟨pairing_one_eq_zero (fun heq ↦ hC (heq ▸ h1_mem)),
        pairing_eq_zero_of_ne (fun heq ↦ hC (heq ▸ hD₁_mem)),
        pairing_eq_zero_of_ne (fun heq ↦ hC (heq ▸ hD₁i_mem)),
        pairing_eq_zero_of_ne (fun heq ↦ hC (heq ▸ hD₂_mem))⟩
      (by rw [pairing_sdiff_eq_apply S₀ _ hC]; exact Nat.cast_nonneg _)
      (classSumPairing_sum_mul_nonneg (Finset.univ \ S₀) (TauCeti.structureConstant D₁ D₁) D₂ C)
      (classSumPairing_mul_sum_nonneg D₁ (Finset.univ \ S₀) (TauCeti.structureConstant D₂ D₂) C)
  have hK1L_van : ∀ E : ConjClasses H, E ≠ D₁ → classSumPairing (K₁ * L) E = 0 := fun E hED₁ ↦ by
    by_cases hE_mem : E ∈ S₀
    · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hE_mem
      rcases hE_mem with rfl | rfl | rfl | rfl
      · exact hK1L_1
      · exact absurd rfl hED₁
      · exact hK1L_D₁i
      · exact hK1L_D₂
    · exact hK1L_out E hE_mem
  have hK1L_smul := eq_smul_classSum_of_vanishing
    (Subalgebra.mul_mem _ (TauCeti.classSum_mem_center ℚ D₁) (classSum_sum_mem_center _ _))
    D₁ hK1L_van
  by_cases hL0 : ∃ C₀ ∈ Finset.univ \ S₀, 0 < TauCeti.structureConstant D₂ D₂ C₀
  · obtain ⟨C₀, hC₀_mem, hC₀_pos⟩ := hL0
    exact descent_contradiction hih hD hA hne
      (fun h1 ↦ (Finset.mem_sdiff.mp hC₀_mem).2 (by subst h1; exact h1_mem))
      (absorbs_class_of_smul_eq hK1L_smul hC₀_mem hC₀_pos)
  · push Not at hL0
    have hw_pos : 0 < (n₂ : ℚ) * q₂ / q₁ := div_pos (mul_pos hn₂_pos hq₂_pos) hq₁_pos
    have hD₂_sq_eq : D₂.carrier * D₂⁻¹.carrier = (1 : Set H) ∪ D₁.carrier ∪ D₁⁻¹.carrier := by
      refine carrier_mul_inv_eq_three_union D₂ D₁ ?_ ?_ ?_
      · rw [← hD₂_real]; exact Nat.cast_pos.mp (by rw [hD₂D₂D₁]; exact hw_pos)
      · rw [← hD₂_real]; exact Nat.cast_pos.mp (by rw [hD₂D₂D₁i]; exact hw_pos)
      · intro C hC; rw [← hD₂_real]; by_cases hCD₂ : C = D₂
        · rw [hCD₂]; exact Nat.cast_eq_zero.mp hs_zero
        · exact Nat.eq_zero_of_le_zero (hL0 C (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hmem ↦ hC (by
              simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd rfl hCD₂)⟩))
    exact hA (lemma_2_2 D₂ D₁ hD₂_sq_eq hD₂_real)

private lemma case2_hEqA_eq {H : Type u} [Group H]
    (K₁ K₁i K₂ K₂i M₁₁ : MonoidAlgebra ℚ H) (q₁ q₂ n₁ n₂ l₁ j₁ d₁ : ℚ)
    (hK12 : K₁ * K₂ = n₁ • K₁i + n₂ • K₂)
    (hK1_sq : K₁ * K₁ = j₁ • K₁ + d₁ • K₁i + (l₁ * q₁ / q₂) • K₂ + (n₁ * q₁ / q₂) • K₂i + M₁₁)
    (hK2i2 : K₂i * K₂ = K₂ * K₂i) :
    j₁ • (K₁ * K₂) + d₁ • (K₁i * K₂) + (l₁ * q₁ / q₂) • (K₂ * K₂) +
      (n₁ * q₁ / q₂) • (K₂ * K₂i) + M₁₁ * K₂ = n₁ • (K₁ * K₁i) + n₂ • (K₁ * K₂) := by
  calc j₁ • (K₁ * K₂) + d₁ • (K₁i * K₂) + (l₁ * q₁ / q₂) • (K₂ * K₂) +
        (n₁ * q₁ / q₂) • (K₂ * K₂i) + M₁₁ * K₂
      = (j₁ • K₁ + d₁ • K₁i + (l₁ * q₁ / q₂) • K₂ + (n₁ * q₁ / q₂) • K₂i + M₁₁) * K₂ := by
          rw [add_mul, add_mul, add_mul, add_mul, Algebra.smul_mul_assoc,
            Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hK2i2]
    _ = n₁ • (K₁ * K₁i) + n₂ • (K₁ * K₂) := by
          rw [← hK1_sq, mul_assoc]; nth_rw 1 [hK12]; rw [mul_add, Algebra.mul_smul_comm,
            Algebra.mul_smul_comm]

private lemma case2_hEqB_eq {H : Type u} [Group H]
    (K₁ K₁i K₂ K₂i N₂ : MonoidAlgebra ℚ H) (q₁ q₂ n₁ n₂ : ℚ)
    (hK12 : K₁ * K₂ = n₁ • K₁i + n₂ • K₂)
    (hK2_K2i : K₂ * K₂i = q₂ • (1 : MonoidAlgebra ℚ H) +
      (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i + N₂) :
    n₁ • (K₁i * K₂i) + n₂ • (K₂ * K₂i) =
      q₂ • K₁ + (n₂ * q₂ / q₁) • (K₁ * K₁) + (n₂ * q₂ / q₁) • (K₁ * K₁i) + K₁ * N₂ := by
  calc n₁ • (K₁i * K₂i) + n₂ • (K₂ * K₂i)
      = (n₁ • K₁i + n₂ • K₂) * K₂i := by
          rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
    _ = q₂ • K₁ + (n₂ * q₂ / q₁) • (K₁ * K₁) + (n₂ * q₂ / q₁) • (K₁ * K₁i) + K₁ * N₂ := by
          rw [← hK12, mul_assoc, hK2_K2i, mul_add, mul_add, mul_add, Algebra.mul_smul_comm, mul_one,
            Algebra.mul_smul_comm, Algebra.mul_smul_comm]

private lemma case2_bounds {H : Type u} [Group H] [Finite H] (D₁ D₁i D₂ D₂i : ConjClasses H)
    (K₁ K₁i K₂ K₂i M₁₁ M₁₂' M₂₂ N₁ N₂ : MonoidAlgebra ℚ H)
    (q₁ q₂ n₁ n₂ l₁ l₂ j₁ j₂ d₁ d₂ : ℚ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hj₂ : 0 ≤ j₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hK12 : K₁ * K₂ = n₁ • K₁i + n₂ • K₂) (hK1i2i : K₁i * K₂i = n₁ • K₁ + n₂ • K₂i)
    (hK1i_K2 : K₁i * K₂ = l₁ • K₁ + n₂ • K₂ + l₂ • K₂i + M₁₂')
    (hK1_sq : K₁ * K₁ = j₁ • K₁ + d₁ • K₁i + (l₁ * q₁ / q₂) • K₂ + (n₁ * q₁ / q₂) • K₂i + M₁₁)
    (hK2_sq : K₂ * K₂ = (l₂ * q₂ / q₁) • K₁ + j₂ • K₂ + d₂ • K₂i + M₂₂)
    (hK1_K1i : K₁ * K₁i = q₁ • (1 : MonoidAlgebra ℚ H) + j₁ • K₁ + j₁ • K₁i + N₁)
    (hK2_K2i : K₂ * K₂i = q₂ • (1 : MonoidAlgebra ℚ H) +
      (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i + j₂ • K₂ + j₂ • K₂i + N₂)
    (hK2i2 : K₂i * K₂ = K₂ * K₂i)
    (hpD₂i : Pair5 K₁ K₁i K₂ K₂i D₂i 0 0 0 0 1) (hpD₁ : Pair5 K₁ K₁i K₂ K₂i D₁ 0 1 0 0 0)
    (hpD₁i : Pair5 K₁ K₁i K₂ K₂i D₁i 0 0 1 0 0) (hpD₂ : Pair5 K₁ K₁i K₂ K₂i D₂ 0 0 0 1 0)
    (hrem : ∀ E, E = D₁ ∨ E = D₁i ∨ E = D₂ ∨ E = D₂i →
      classSumPairing M₁₁ E = 0 ∧ classSumPairing M₁₂' E = 0 ∧
        classSumPairing M₂₂ E = 0 ∧ classSumPairing N₁ E = 0 ∧ classSumPairing N₂ E = 0)
    (hD₂i_M11K2_nn : 0 ≤ classSumPairing (M₁₁ * K₂) D₂i)
    (hD₁_M11K2_nn : 0 ≤ classSumPairing (M₁₁ * K₂) D₁)
    (hD₁i_K1N2_nn : 0 ≤ classSumPairing (K₁ * N₂) D₁i)
    (hD₂_K1N2_nn : 0 ≤ classSumPairing (K₁ * N₂) D₂) :
    j₂ = 0 ∧ d₁ = 0 ∧ j₁ = n₂ ∧ l₁ = 0 ∧
      classSumPairing (K₁ * N₂) D₁i = 0 ∧ classSumPairing (K₁ * N₂) D₂ = 0 ∧
      classSumPairing (K₁ * N₂) D₂i = 0 := by
  have hD₁_rem := hrem D₁ (Or.inl rfl)
  have hD₁i_rem := hrem D₁i (Or.inr (Or.inl rfl))
  have hD₂_rem := hrem D₂ (Or.inr (Or.inr (Or.inl rfl)))
  have hD₂i_rem := hrem D₂i (Or.inr (Or.inr (Or.inr rfl)))
  have hEqA := case2_hEqA_eq K₁ K₁i K₂ K₂i M₁₁ q₁ q₂ n₁ n₂ l₁ j₁ d₁ hK12 hK1_sq hK2i2
  have hp_D₂i := congrArg (fun z ↦ classSumPairing z D₂i) hEqA
  rw [hK12, hK1i_K2, hK2_sq, hK2_K2i, hK1_K1i] at hp_D₂i
  simp only [classSumPairing_add, classSumPairing_smul, hpD₂i.1, hpD₂i.2.1, hpD₂i.2.2.1,
    hpD₂i.2.2.2.1, hpD₂i.2.2.2.2, hD₂i_rem.2.1, hD₂i_rem.2.2.1, hD₂i_rem.2.2.2.1,
    hD₂i_rem.2.2.2.2, mul_one, mul_zero, add_zero, zero_add] at hp_D₂i
  have hw_n1 : 0 < n₁ * q₁ / q₂ := div_pos (mul_pos hn₁ hq₁) hq₂
  have hwj₂ : (n₁ * q₁ / q₂) * j₂ = 0 := by
    linarith only [hp_D₂i, mul_nonneg hd₁ hl₂,
      mul_nonneg (div_nonneg (mul_nonneg hl₁ hq₁.le) hq₂.le) hd₂, hD₂i_M11K2_nn,
      mul_nonneg hw_n1.le hj₂]
  have hj₂0 : j₂ = 0 := (mul_eq_zero.mp hwj₂).resolve_left hw_n1.ne'
  have hp_D₁ := congrArg (fun z ↦ classSumPairing z D₁) hEqA
  rw [hK12, hK1i_K2, hK2_sq, hK2_K2i, hK1_K1i] at hp_D₁
  simp only [classSumPairing_add, classSumPairing_smul, hpD₁.1, hpD₁.2.1, hpD₁.2.2.1,
    hpD₁.2.2.2.1, hpD₁.2.2.2.2, hD₁_rem.2.1, hD₁_rem.2.2.1, hD₁_rem.2.2.2.1, hD₁_rem.2.2.2.2,
    mul_one, mul_zero, add_zero, zero_add] at hp_D₁
  have hc1 : (l₁ * q₁ / q₂) * (l₂ * q₂ / q₁) = l₁ * l₂ := by field_simp [hq₁.ne', hq₂.ne']
  have hc2 : (n₁ * q₁ / q₂) * (n₂ * q₂ / q₁) = n₁ * n₂ := by field_simp [hq₁.ne', hq₂.ne']
  rw [hc1, hc2] at hp_D₁
  have hn₂_le_j₁ : n₂ ≤ j₁ := le_of_mul_le_mul_left
    (by linarith only [hp_D₁, mul_nonneg hd₁ hl₁, mul_nonneg hl₁ hl₂, hD₁_M11K2_nn]) hn₁
  have hK2_K2i' : K₂ * K₂i = q₂ • (1 : MonoidAlgebra ℚ H) +
      (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i + N₂ := by
    rw [hK2_K2i, hj₂0, zero_smul, add_zero, zero_smul, add_zero]
  have hEqB := case2_hEqB_eq K₁ K₁i K₂ K₂i N₂ q₁ q₂ n₁ n₂ hK12 hK2_K2i'
  have hp_D₁i := congrArg (fun z ↦ classSumPairing z D₁i) hEqB
  rw [hK1i2i, hK2_K2i', hK1_sq, hK1_K1i] at hp_D₁i
  simp only [classSumPairing_add, classSumPairing_smul, hpD₁i.1, hpD₁i.2.1, hpD₁i.2.2.1,
    hpD₁i.2.2.2.1, hpD₁i.2.2.2.2, hD₁i_rem.1, hD₁i_rem.2.2.2.1, hD₁i_rem.2.2.2.2, mul_one,
    mul_zero, add_zero, zero_add] at hp_D₁i
  set w := n₂ * q₂ / q₁; have hw : 0 < w := div_pos (mul_pos hn₂ hq₂) hq₁
  have hle : n₂ * w ≤ j₁ * w := mul_le_mul_of_nonneg_right hn₂_le_j₁ hw.le
  have hwd0 : w * d₁ = 0 := by linarith only [hp_D₁i, hle, mul_nonneg hw.le hd₁, hD₁i_K1N2_nn]
  have hd₁0 : d₁ = 0 := (mul_eq_zero.mp hwd0).resolve_left hw.ne'
  have hjw0 : w * j₁ = n₂ * w := by linarith only [hp_D₁i, hwd0, hD₁i_K1N2_nn, hle]
  have hp_D₂ := congrArg (fun z ↦ classSumPairing z D₂) hEqB
  rw [hK1i2i, hK2_K2i', hK1_sq, hK1_K1i] at hp_D₂
  simp only [classSumPairing_add, classSumPairing_smul, hpD₂.1, hpD₂.2.1, hpD₂.2.2.1,
    hpD₂.2.2.2.1, hpD₂.2.2.2.2, hD₂_rem.1, hD₂_rem.2.2.2.1, hD₂_rem.2.2.2.2, mul_one, mul_zero,
    add_zero, zero_add] at hp_D₂
  have hc_n2l1 : w * (l₁ * q₁ / q₂) = n₂ * l₁ := by dsimp [w]; field_simp [hq₁.ne', hq₂.ne']
  rw [hc_n2l1] at hp_D₂
  have hnl0 : n₂ * l₁ = 0 := by linarith only [hp_D₂, mul_nonneg hn₂.le hl₁, hD₂_K1N2_nn]
  have hp_D₂iB := congrArg (fun z ↦ classSumPairing z D₂i) hEqB
  rw [hK1i2i, hK2_K2i', hK1_sq, hK1_K1i] at hp_D₂iB
  simp only [classSumPairing_add, classSumPairing_smul, hpD₂i.1, hpD₂i.2.1, hpD₂i.2.2.1,
    hpD₂i.2.2.2.1, hpD₂i.2.2.2.2, hD₂i_rem.1, hD₂i_rem.2.2.2.1, hD₂i_rem.2.2.2.2, mul_one,
    mul_zero, add_zero, zero_add] at hp_D₂iB
  have hc_n2n1 : w * (n₁ * q₁ / q₂) = n₂ * n₁ := by dsimp [w]; field_simp [hq₁.ne', hq₂.ne']
  rw [hc_n2n1] at hp_D₂iB
  exact ⟨hj₂0, hd₁0, mul_left_cancel₀ hw.ne' (by linarith only [hjw0]),
    (mul_eq_zero.mp hnl0).resolve_left hn₂.ne', by linarith only [hp_D₁i, hwd0, hjw0],
    by linarith only [hp_D₂, hnl0], by linarith only [hp_D₂iB]⟩

private lemma case2_outside {H : Type u} [Group H] [Finite H] (C : ConjClasses H)
    (K₁ K₁i K₂ K₂i M₁₁ N₁ N₂ : MonoidAlgebra ℚ H) (q₁ q₂ n₁ n₂ : ℚ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hK12 : K₁ * K₂ = n₁ • K₁i + n₂ • K₂) (hK1i2i : K₁i * K₂i = n₁ • K₁ + n₂ • K₂i)
    (hK1_sq : K₁ * K₁ = n₂ • K₁ + (n₁ * q₁ / q₂) • K₂i + M₁₁)
    (hK1_K1i : K₁ * K₁i = q₁ • (1 : MonoidAlgebra ℚ H) + n₂ • K₁ + n₂ • K₁i + N₁)
    (hK2_K2i : K₂ * K₂i = q₂ • (1 : MonoidAlgebra ℚ H) +
      (n₂ * q₂ / q₁) • K₁ + (n₂ * q₂ / q₁) • K₁i + N₂)
    (hK2i2 : K₂i * K₂ = K₂ * K₂i) (hpC : Pair5 K₁ K₁i K₂ K₂i C 0 0 0 0 0)
    (hM11_nn : 0 ≤ classSumPairing M₁₁ C) (hM11K2_nn : 0 ≤ classSumPairing (M₁₁ * K₂) C)
    (hK1N2_nn : 0 ≤ classSumPairing (K₁ * N₂) C) :
    classSumPairing (K₁ * N₂) C = 0 ∧
      n₁ * classSumPairing N₁ C = (n₁ * q₁ / q₂) * classSumPairing N₂ C := by
  have hK1' : K₁ * K₁ = n₂ • K₁ + 0 • K₁i + (0 * q₁ / q₂) • K₂ + (n₁ * q₁ / q₂) • K₂i + M₁₁ := by
    simpa using hK1_sq
  have hpA := congrArg (fun z ↦ classSumPairing z C)
    (case2_hEqA_eq K₁ K₁i K₂ K₂i M₁₁ q₁ q₂ n₁ n₂ 0 n₂ 0 hK12 hK1' hK2i2)
  rw [hK12, hK2_K2i, hK1_K1i] at hpA
  simp only [classSumPairing_add, classSumPairing_smul, hpC.1, hpC.2.1, hpC.2.2.1, hpC.2.2.2.1,
    mul_zero, zero_mul, zero_div, add_zero, zero_add] at hpA
  have hpB := congrArg (fun z ↦ classSumPairing z C)
    (case2_hEqB_eq K₁ K₁i K₂ K₂i N₂ q₁ q₂ n₁ n₂ hK12 hK2_K2i)
  rw [hK1i2i, hK2_K2i, hK1_sq, hK1_K1i] at hpB
  simp only [classSumPairing_add, classSumPairing_smul, hpC.1, hpC.2.1, hpC.2.2.1, hpC.2.2.2.2,
    mul_zero, add_zero, zero_add] at hpB
  have hsubst : (n₂ * q₂ / q₁) * classSumPairing N₁ C =
      n₂ * classSumPairing N₂ C + (n₂ * q₂ / (n₁ * q₁)) * classSumPairing (M₁₁ * K₂) C := by
    have hmul := congrArg (fun t : ℚ ↦ (n₂ * q₂ / (n₁ * q₁)) * t) hpA
    have hc1 : (n₂ * q₂ / (n₁ * q₁)) * n₁ = n₂ * q₂ / q₁ := by field_simp [hn₁.ne', hq₁.ne']
    have hc2 : (n₂ * q₂ / (n₁ * q₁)) * (n₁ * q₁ / q₂) = n₂ := by
      field_simp [hn₁.ne', hq₁.ne', hq₂.ne']
    rw [mul_add, ← mul_assoc, hc2, ← mul_assoc, hc1] at hmul; exact hmul.symm
  rw [hsubst] at hpB
  have hw1 : 0 < n₂ * q₂ / q₁ := div_pos (mul_pos hn₂ hq₂) hq₁
  have hw2 : 0 < n₂ * q₂ / (n₁ * q₁) := div_pos (mul_pos hn₂ hq₂) (mul_pos hn₁ hq₁)
  have ht1 : 0 ≤ (n₂ * q₂ / q₁) * classSumPairing M₁₁ C := mul_nonneg hw1.le hM11_nn
  have ht2 : 0 ≤ (n₂ * q₂ / (n₁ * q₁)) * classSumPairing (M₁₁ * K₂) C :=
    mul_nonneg hw2.le hM11K2_nn
  have hM11K2_0 : (n₂ * q₂ / (n₁ * q₁)) * classSumPairing (M₁₁ * K₂) C = 0 :=
    by linarith only [hpB, ht1, ht2, hK1N2_nn]
  rw [(mul_eq_zero.mp hM11K2_0).resolve_left hw2.ne', add_zero] at hpA
  exact ⟨by linarith only [hpB, ht1, ht2, hK1N2_nn], hpA.symm⟩

private lemma theorem_B_case2_contradiction {H : Type u} [Group H] [Finite H]
    (hih : ∀ (m : ℕ), m < Nat.card H → ∀ {H' : Type u} [Group H'] [Finite H'],
      Nat.card H' = m → ∀ (D₁' D₂' : ConjClasses H'),
        D₁'.carrier * D₂'.carrier = D₁'⁻¹.carrier ∪ D₂'.carrier → D₁' ≠ D₁'⁻¹ → D₁' = D₂')
    {D₁ D₂ : ConjClasses H} (hD : D₁.carrier * D₂.carrier = D₁⁻¹.carrier ∪ D₂.carrier)
    (hA : D₁ ≠ D₁⁻¹) (hne : D₁ ≠ D₂)
    (hD₁1 : D₁ ≠ 1) (hD₁i1 : D₁⁻¹ ≠ 1) (hD₂1 : D₂ ≠ 1) (hD₂i1 : D₂⁻¹ ≠ 1)
    (hD₂_ne_D₁i : D₂ ≠ D₁⁻¹) (hD₂_real : D₂ ≠ D₂⁻¹) : False := by
  classical
  let hfin : Fintype H := Fintype.ofFinite H
  let K₁ := TauCeti.classSum ℚ D₁; let K₁i := TauCeti.classSum ℚ D₁⁻¹
  let K₂ := TauCeti.classSum ℚ D₂; let K₂i := TauCeti.classSum ℚ D₂⁻¹
  let q₁ : ℚ := Nat.card D₁.carrier; let q₂ : ℚ := Nat.card D₂.carrier
  have hq₁_pos : 0 < q₁ := Nat.cast_pos.mpr (ConjClasses.card_carrier_pos D₁)
  have hq₂_pos : 0 < q₂ := Nat.cast_pos.mpr (ConjClasses.card_carrier_pos D₂)
  let n₁ := TauCeti.structureConstant D₁ D₂ D₁⁻¹; let n₂ := TauCeti.structureConstant D₁ D₂ D₂
  have hn₁_pos : 0 < (n₁ : ℚ) :=
    Nat.cast_pos.mpr (structureConstant_pos_iff_subset.mpr (hD ▸ Set.subset_union_left))
  have hn₂_pos : 0 < (n₂ : ℚ) :=
    Nat.cast_pos.mpr (structureConstant_pos_iff_subset.mpr (hD ▸ Set.subset_union_right))
  have hD₁_ne_D₂i : D₁ ≠ D₂⁻¹ := fun heq ↦ hD₂_ne_D₁i (by rw [← inv_inv D₂, ← heq])
  have hD₁i_ne_D₂i : D₁⁻¹ ≠ D₂⁻¹ := fun heq ↦ hne (by rw [← inv_inv D₁, ← inv_inv D₂, heq])
  have hvan12 := structureConstant_eq_zero_of_subset_two hD
  have hK12 : K₁ * K₂ = (n₁ : ℚ) • K₁i + (n₂ : ℚ) • K₂ := classSum_mul_eq_two hD hD₂_ne_D₁i.symm
  have hK1i2i : K₁i * K₂i = (n₁ : ℚ) • K₁ + (n₂ : ℚ) • K₂i := by
    have hvan1i2i : ∀ C ∉ ({D₁, D₂⁻¹} : Finset (ConjClasses H)),
        TauCeti.structureConstant D₁⁻¹ D₂⁻¹ C = 0 := fun C hC ↦ by
      rw [← inv_inv C, structureConstant_inv]; refine hvan12 C⁻¹ fun hmem ↦ hC ?_
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (by rw [← inv_inv C, h1, inv_inv]))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (by rw [← inv_inv C, Finset.mem_singleton.mp h2]))
    dsimp [K₁i, K₂i, K₁]; rw [classSum_mul_decomp_outside_zero hvan1i2i,
      Finset.sum_pair hD₁_ne_D₂i, show TauCeti.structureConstant D₁⁻¹ D₂⁻¹ D₁ = n₁ from
        by simpa [inv_inv] using structureConstant_inv D₁ D₂ D₁⁻¹, structureConstant_inv D₁ D₂ D₂]
  let S₀ : Finset (ConjClasses H) := {1, D₁, D₁⁻¹, D₂, D₂⁻¹}
  have h1_not : (1 : ConjClasses H) ∉ ({D₁, D₁⁻¹, D₂, D₂⁻¹} : Finset (ConjClasses H)) := by
    simp [hD₁1.symm, hD₁i1.symm, hD₂1.symm, hD₂i1.symm]
  have hD₁_not : D₁ ∉ ({D₁⁻¹, D₂, D₂⁻¹} : Finset (ConjClasses H)) := by simp [hA, hne, hD₁_ne_D₂i]
  have hD₁i_not : D₁⁻¹ ∉ ({D₂, D₂⁻¹} : Finset (ConjClasses H)) := by
    simp [hD₂_ne_D₁i.symm, hD₁i_ne_D₂i]
  let l₁ : ℚ := TauCeti.structureConstant D₁ D₂⁻¹ D₁⁻¹
  let l₂ : ℚ := TauCeti.structureConstant D₁ D₂⁻¹ D₂
  let j₁ : ℚ := TauCeti.structureConstant D₁ D₁ D₁; let j₂ : ℚ := TauCeti.structureConstant D₂ D₂ D₂
  let d₁ : ℚ := TauCeti.structureConstant D₁ D₁ D₁⁻¹
  let d₂ : ℚ := TauCeti.structureConstant D₂ D₂ D₂⁻¹
  let M₁₂' : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₁⁻¹ D₂ C : ℚ) • TauCeti.classSum ℚ C
  let M₁₁ : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₁ D₁ C : ℚ) • TauCeti.classSum ℚ C
  let M₂₂ : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₂ D₂ C : ℚ) • TauCeti.classSum ℚ C
  let N₁ : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₁ D₁⁻¹ C : ℚ) • TauCeti.classSum ℚ C
  let N₂ : MonoidAlgebra ℚ H := ∑ C ∈ Finset.univ \ S₀,
    (TauCeti.structureConstant D₂ D₂⁻¹ C : ℚ) • TauCeti.classSum ℚ C
  have hsc_1_1i_2 : TauCeti.structureConstant D₁ D₁⁻¹ D₂ = 0 := by
    have hrec := structureConstant_cast_eq_div D₁ D₂ D₁
    rw [hvan12 D₁ (by simp [hA, hne]), Nat.cast_zero] at hrec
    have h0 : TauCeti.structureConstant D₁ D₁⁻¹ D₂⁻¹ = 0 := by
      by_contra hne0
      exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hne0) hq₂_pos.ne') hq₁_pos.ne' hrec.symm
    rwa [← structureConstant_self_inv_inv D₁ D₂]
  have hsc_1_1i_2i : TauCeti.structureConstant D₁ D₁⁻¹ D₂⁻¹ = 0 := by
    rwa [structureConstant_self_inv_inv]
  have hsc_1_2i_1 : TauCeti.structureConstant D₁ D₂⁻¹ D₁ = 0 := by
    have hrec := structureConstant_cast_eq_div D₁ D₂⁻¹ D₁
    rw [inv_inv, ConjClasses.card_carrier_inv, hsc_1_1i_2, Nat.cast_zero, zero_mul, zero_div]
      at hrec
    exact Nat.cast_eq_zero.mp hrec
  have hK1i_K2 : K₁i * K₂ = l₁ • K₁ + (n₂ : ℚ) • K₂ + l₂ • K₂i + M₁₂' := by
    have hcD₁i : TauCeti.structureConstant D₁⁻¹ D₂ D₁⁻¹ = 0 := by
      have hinv := structureConstant_inv D₁ D₂⁻¹ D₁; rwa [inv_inv, hsc_1_2i_1] at hinv
    have hcD₂ : TauCeti.structureConstant D₁⁻¹ D₂ D₂ = n₂ := by
      have hrec := structureConstant_cast_eq_div D₁ D₂⁻¹ D₂⁻¹
      rw [inv_inv, ConjClasses.card_carrier_inv] at hrec
      change (TauCeti.structureConstant D₁ D₂⁻¹ D₂⁻¹ : ℚ) = (n₂ : ℚ) * q₂ / q₂ at hrec
      rw [mul_div_cancel_right₀ _ hq₂_pos.ne'] at hrec
      have hinv := structureConstant_inv D₁ D₂⁻¹ D₂⁻¹
      rw [inv_inv] at hinv
      exact hinv.trans (Nat.cast_injective hrec)
    dsimp [K₁, K₁i, K₂, K₂i, l₁, l₂, M₁₂', S₀]
    rw [classSum_mul_decomp_5 D₁⁻¹ D₂ D₁ D₁⁻¹ D₂ D₂⁻¹ h1_not hD₁_not hD₁i_not hD₂_real,
      structureConstant_one_right, ite_eq_right hD₁i_ne_D₂i,
      show TauCeti.structureConstant D₁⁻¹ D₂ D₁ = TauCeti.structureConstant D₁ D₂⁻¹ D₁⁻¹ from
        by simpa [inv_inv] using structureConstant_inv D₁ D₂⁻¹ D₁⁻¹,
      hcD₁i, hcD₂, show TauCeti.structureConstant D₁⁻¹ D₂ D₂⁻¹ =
        TauCeti.structureConstant D₁ D₂⁻¹ D₂ from
        by simpa [inv_inv] using structureConstant_inv D₁ D₂⁻¹ D₂,
      Nat.cast_zero, zero_smul, zero_smul, zero_add]; abel
  have hK1_sq : K₁ * K₁ = j₁ • K₁ + d₁ • K₁i + (l₁ * q₁ / q₂) • K₂ +
      ((n₁ : ℚ) * q₁ / q₂) • K₂i + M₁₁ := by
    have hcD₂i : (TauCeti.structureConstant D₁ D₁ D₂⁻¹ : ℚ) = (n₁ : ℚ) * q₁ / q₂ := by
      have hrec := structureConstant_cast_eq_div D₁ D₁ D₂⁻¹
      rwa [inv_inv, ConjClasses.card_carrier_inv] at hrec
    dsimp [K₁, K₁i, K₂, K₂i, j₁, d₁, M₁₁, S₀]
    rw [classSum_mul_decomp_5 D₁ D₁ D₁ D₁⁻¹ D₂ D₂⁻¹ h1_not hD₁_not hD₁i_not hD₂_real,
      structureConstant_one_right, ite_eq_right hA, structureConstant_cast_eq_div D₁ D₁ D₂,
      hcD₂i, Nat.cast_zero, zero_smul, zero_add]
  have hK2_sq : K₂ * K₂ = (l₂ * q₂ / q₁) • K₁ + j₂ • K₂ + d₂ • K₂i + M₂₂ := by
    have hcD₁ : (TauCeti.structureConstant D₂ D₂ D₁ : ℚ) = l₂ * q₂ / q₁ := by
      have hrec := structureConstant_cast_eq_div D₂ D₂ D₁
      rwa [TauCeti.structureConstant_comm D₂ D₁⁻¹ D₂⁻¹, show
        TauCeti.structureConstant D₁⁻¹ D₂ D₂⁻¹ = TauCeti.structureConstant D₁ D₂⁻¹ D₂ from
          by simpa [inv_inv] using structureConstant_inv D₁ D₂⁻¹ D₂] at hrec
    have hcD₁i : TauCeti.structureConstant D₂ D₂ D₁⁻¹ = 0 := by
      have hrec := structureConstant_cast_eq_div D₂ D₂ D₁⁻¹
      rw [inv_inv, TauCeti.structureConstant_comm D₂ D₁ D₂⁻¹,
        hvan12 D₂⁻¹ (by simp [hD₂_real.symm, hD₁i_ne_D₂i.symm]), Nat.cast_zero, zero_mul,
        zero_div] at hrec
      exact Nat.cast_eq_zero.mp hrec
    dsimp [K₁, K₂, K₂i, j₂, d₂, M₂₂, S₀]
    rw [classSum_mul_decomp_5 D₂ D₂ D₁ D₁⁻¹ D₂ D₂⁻¹ h1_not hD₁_not hD₁i_not hD₂_real,
      structureConstant_one_right, ite_eq_right hD₂_real, hcD₁, hcD₁i,
      Nat.cast_zero, zero_smul, zero_smul, zero_add, add_zero]
  obtain ⟨hcD₁_self, hcD₁i_self⟩ := structureConstant_self_inv_self D₁
  obtain ⟨hcD₂_self, hcD₂i_self⟩ := structureConstant_self_inv_self D₂
  have hK1_K1i : K₁ * K₁i = q₁ • (1 : MonoidAlgebra ℚ H) + j₁ • K₁ + j₁ • K₁i + N₁ := by
    have hc1 : (TauCeti.structureConstant D₁ D₁⁻¹ 1 : ℚ) = q₁ := by
      exact_mod_cast (by rw [structureConstant_one_right, ite_eq_left (inv_inv D₁).symm])
    dsimp [K₁, K₁i, j₁, N₁, S₀]
    rw [classSum_mul_decomp_5 D₁ D₁⁻¹ D₁ D₁⁻¹ D₂ D₂⁻¹ h1_not hD₁_not hD₁i_not hD₂_real,
      hc1, hcD₁_self, hcD₁i_self, hsc_1_1i_2, hsc_1_1i_2i]
    simp only [Nat.cast_zero, zero_smul, add_zero]
  have hK2_K2i : K₂ * K₂i = q₂ • (1 : MonoidAlgebra ℚ H) +
      ((n₂ : ℚ) * q₂ / q₁) • K₁ + ((n₂ : ℚ) * q₂ / q₁) • K₁i +
      j₂ • K₂ + j₂ • K₂i + N₂ := by
    have hc1 : (TauCeti.structureConstant D₂ D₂⁻¹ 1 : ℚ) = q₂ := by
      exact_mod_cast (by rw [structureConstant_one_right, ite_eq_left (inv_inv D₂).symm])
    have hcD₁i : (TauCeti.structureConstant D₂ D₂⁻¹ D₁⁻¹ : ℚ) = (n₂ : ℚ) * q₂ / q₁ := by
      have hrec := structureConstant_cast_eq_div D₂ D₂⁻¹ D₁⁻¹; simp_rw [inv_inv] at hrec
      rwa [TauCeti.structureConstant_comm D₂ D₁ D₂, ConjClasses.card_carrier_inv,
        ConjClasses.card_carrier_inv] at hrec
    have hcD₁ : (TauCeti.structureConstant D₂ D₂⁻¹ D₁ : ℚ) = (n₂ : ℚ) * q₂ / q₁ := by
      rw [← structureConstant_self_inv_inv D₂ D₁, hcD₁i]
    dsimp [K₁, K₁i, K₂, K₂i, j₂, N₂, S₀]
    rw [classSum_mul_decomp_5 D₂ D₂⁻¹ D₁ D₁⁻¹ D₂ D₂⁻¹ h1_not hD₁_not hD₁i_not hD₂_real,
      hc1, hcD₁, hcD₁i, hcD₂_self, hcD₂i_self]
  have h1_mem : (1 : ConjClasses H) ∈ S₀ := by simp [S₀]
  have hS₀_mem : D₁ ∈ S₀ ∧ D₁⁻¹ ∈ S₀ ∧ D₂ ∈ S₀ ∧ D₂⁻¹ ∈ S₀ := by simp [S₀]
  have hrem_S₀ : ∀ E, E = D₁ ∨ E = D₁⁻¹ ∨ E = D₂ ∨ E = D₂⁻¹ →
      classSumPairing M₁₁ E = 0 ∧ classSumPairing M₁₂' E = 0 ∧
        classSumPairing M₂₂ E = 0 ∧ classSumPairing N₁ E = 0 ∧ classSumPairing N₂ E = 0 := by
    intro E hE
    have hES : E ∈ S₀ := by rcases hE with rfl | rfl | rfl | rfl <;> simp [S₀]
    exact ⟨pairing_sdiff_eq_zero S₀ _ hES, pairing_sdiff_eq_zero S₀ _ hES,
      pairing_sdiff_eq_zero S₀ _ hES, pairing_sdiff_eq_zero S₀ _ hES,
      pairing_sdiff_eq_zero S₀ _ hES⟩
  obtain ⟨hj₂_zero, hd₁_zero, hj₁_eq, hl₁_zero, hK1N2_D₁i, hK1N2_D₂, hK1N2_D₂i⟩ :=
    case2_bounds D₁ D₁⁻¹ D₂ D₂⁻¹ K₁ K₁i K₂ K₂i M₁₁ M₁₂' M₂₂ N₁ N₂ q₁ q₂ n₁ n₂ l₁ l₂ j₁ j₂ d₁ d₂
      hq₁_pos hq₂_pos hn₁_pos hn₂_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hK12 hK1i2i hK1i_K2 hK1_sq hK2_sq hK1_K1i hK2_K2i (classSum_comm D₂⁻¹ D₂)
      ⟨pairing_one_eq_zero hD₂i1, pairing_eq_zero_of_ne hD₁_ne_D₂i,
        pairing_eq_zero_of_ne hD₁i_ne_D₂i, pairing_eq_zero_of_ne hD₂_real,
        pairing_eq_one_self D₂⁻¹⟩
      ⟨pairing_one_eq_zero hD₁1, pairing_eq_one_self D₁, pairing_eq_zero_of_ne hA.symm,
        pairing_eq_zero_of_ne hne.symm, pairing_eq_zero_of_ne hD₁_ne_D₂i.symm⟩
      ⟨pairing_one_eq_zero hD₁i1, pairing_eq_zero_of_ne hA, pairing_eq_one_self D₁⁻¹,
        pairing_eq_zero_of_ne hD₂_ne_D₁i, pairing_eq_zero_of_ne hD₁i_ne_D₂i.symm⟩
      ⟨pairing_one_eq_zero hD₂1, pairing_eq_zero_of_ne hne,
        pairing_eq_zero_of_ne hD₂_ne_D₁i.symm, pairing_eq_one_self D₂,
        pairing_eq_zero_of_ne hD₂_real.symm⟩
      hrem_S₀
      (classSumPairing_sum_mul_nonneg (Finset.univ \ S₀) (TauCeti.structureConstant D₁ D₁) D₂ D₂⁻¹)
      (classSumPairing_sum_mul_nonneg (Finset.univ \ S₀) (TauCeti.structureConstant D₁ D₁) D₂ D₁)
      (classSumPairing_mul_sum_nonneg D₁ (Finset.univ \ S₀)
        (TauCeti.structureConstant D₂ D₂⁻¹) D₁⁻¹)
      (classSumPairing_mul_sum_nonneg D₁ (Finset.univ \ S₀)
        (TauCeti.structureConstant D₂ D₂⁻¹) D₂)
  have hK1N2_1 : classSumPairing (K₁ * N₂) 1 = 0 :=
    classSumPairing_mul_sum_one_eq_zero _ (by simp [S₀])
  have hK1_sq' : K₁ * K₁ = (n₂ : ℚ) • K₁ + ((n₁ : ℚ) * q₁ / q₂) • K₂i + M₁₁ := by
    rw [hK1_sq, hj₁_eq, hd₁_zero, hl₁_zero, zero_mul, zero_div, zero_smul, zero_smul,
      add_zero, add_zero]
  have hK1_K1i' : K₁ * K₁i = q₁ • (1 : MonoidAlgebra ℚ H) +
      (n₂ : ℚ) • K₁ + (n₂ : ℚ) • K₁i + N₁ := by rw [hK1_K1i, hj₁_eq]
  have hK2_K2i' : K₂ * K₂i = q₂ • (1 : MonoidAlgebra ℚ H) +
      ((n₂ : ℚ) * q₂ / q₁) • K₁ + ((n₂ : ℚ) * q₂ / q₁) • K₁i + N₂ := by
    rw [hK2_K2i, hj₂_zero, zero_smul, add_zero, zero_smul, add_zero]
  have hout_all : ∀ C : ConjClasses H, C ∉ S₀ →
      classSumPairing (K₁ * N₂) C = 0 ∧
        (n₁ : ℚ) * classSumPairing N₁ C = ((n₁ : ℚ) * q₁ / q₂) * classSumPairing N₂ C :=
    fun C hC ↦ case2_outside C K₁ K₁i K₂ K₂i M₁₁ N₁ N₂ q₁ q₂ n₁ n₂
      hq₁_pos hq₂_pos hn₁_pos hn₂_pos hK12 hK1i2i hK1_sq' hK1_K1i' hK2_K2i'
      (classSum_comm D₂⁻¹ D₂)
      ⟨pairing_one_eq_zero (fun heq ↦ hC (heq ▸ h1_mem)),
        pairing_eq_zero_of_ne (fun heq ↦ hC (heq ▸ hS₀_mem.1)),
        pairing_eq_zero_of_ne (fun heq ↦ hC (heq ▸ hS₀_mem.2.1)),
        pairing_eq_zero_of_ne (fun heq ↦ hC (heq ▸ hS₀_mem.2.2.1)),
        pairing_eq_zero_of_ne (fun heq ↦ hC (heq ▸ hS₀_mem.2.2.2))⟩
      (by rw [pairing_sdiff_eq_apply S₀ _ hC]; exact Nat.cast_nonneg _)
      (classSumPairing_sum_mul_nonneg (Finset.univ \ S₀) (TauCeti.structureConstant D₁ D₁) D₂ C)
      (classSumPairing_mul_sum_nonneg D₁ (Finset.univ \ S₀)
        (TauCeti.structureConstant D₂ D₂⁻¹) C)
  have hK1N2_van : ∀ E : ConjClasses H, E ≠ D₁ → classSumPairing (K₁ * N₂) E = 0 := fun E hED₁ ↦ by
    by_cases hE_mem : E ∈ S₀
    · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hE_mem
      rcases hE_mem with rfl | rfl | rfl | rfl | rfl
      · exact hK1N2_1
      · exact absurd rfl hED₁
      · exact hK1N2_D₁i
      · exact hK1N2_D₂
      · exact hK1N2_D₂i
    · exact (hout_all E hE_mem).1
  have hK1N2_smul := eq_smul_classSum_of_vanishing
    (Subalgebra.mul_mem _ (TauCeti.classSum_mem_center ℚ D₁) (classSum_sum_mem_center _ _))
    D₁ hK1N2_van
  by_cases hN₂0 : ∃ C₀ ∈ Finset.univ \ S₀, 0 < TauCeti.structureConstant D₂ D₂⁻¹ C₀
  · obtain ⟨C₀, hC₀_mem, hC₀_pos⟩ := hN₂0
    exact descent_contradiction hih hD hA hne
      (fun h1 ↦ (Finset.mem_sdiff.mp hC₀_mem).2 (by subst h1; exact h1_mem))
      (absorbs_class_of_smul_eq hK1N2_smul hC₀_mem hC₀_pos)
  · push Not at hN₂0
    have hN₁_eq0 : ∀ C ∈ Finset.univ \ S₀, TauCeti.structureConstant D₁ D₁⁻¹ C = 0 := fun C hC ↦ by
      have hC_not : C ∉ S₀ := (Finset.mem_sdiff.mp hC).2
      have hpN2 : classSumPairing N₂ C = 0 := by
        rw [pairing_sdiff_eq_apply S₀ _ hC_not, Nat.eq_zero_of_le_zero (hN₂0 C hC), Nat.cast_zero]
      have hrel := (hout_all C hC_not).2
      rw [pairing_sdiff_eq_apply S₀ _ hC_not, hpN2, mul_zero] at hrel
      exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left hn₁_pos.ne')
    have hj₁_nat : TauCeti.structureConstant D₁ D₁ D₁ = n₂ := Nat.cast_injective hj₁_eq
    have hD₁_mul_inv : D₁.carrier * D₁⁻¹.carrier =
        (1 : Set H) ∪ D₁.carrier ∪ D₁⁻¹.carrier := by
      refine carrier_mul_inv_eq_three_union D₁ D₁ ?_ ?_ ?_
      · rw [hcD₁_self, hj₁_nat]; exact Nat.cast_pos.mp hn₂_pos
      · rw [hcD₁i_self, hj₁_nat]; exact Nat.cast_pos.mp hn₂_pos
      · intro C hC; by_cases hCD₂ : C = D₂
        · rwa [hCD₂]
        · by_cases hCD₂i : C = D₂⁻¹
          · rwa [hCD₂i]
          · exact hN₁_eq0 C (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
              simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl | hEq | hEq
              · exact hC (Finset.mem_insert.mpr (Or.inl rfl))
              · exact hC (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl rfl)))
              · exact hC (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_singleton.mpr rfl)))
              · exact hCD₂ hEq
              · exact hCD₂i hEq⟩)
    obtain ⟨hcl_D₁, -⟩ := theorem_C D₁ hD₁_mul_inv; have hcl_eq := theorem_B_closure_eq D₁ D₂ hD
    obtain ⟨b, hb⟩ := carrier_nonempty D₂
    have hb_cl : b ∈ (Subgroup.closure D₁.carrier : Set H) := by
      change b ∈ Subgroup.closure D₁.carrier; rw [hcl_eq]; exact Subgroup.subset_closure hb
    rw [hcl_D₁, hD₁_mul_inv] at hb_cl; rcases hb_cl with (hb1 | hbD₁) | hbD₁i
    · exact hD₂1 (one_mem_carrier_iff.mp (hb1 ▸ hb))
    · exact hne ((ConjClasses.mem_carrier_iff_mk_eq.mp hbD₁).symm.trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hb))
    · exact hD₂_ne_D₁i ((ConjClasses.mem_carrier_iff_mk_eq.mp hb).symm.trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hbD₁i))

/-- If $A$ and $B$ are conjugacy classes of a finite group $G$ satisfying
$A B = A^{-1} \cup B$ and $A \neq A^{-1}$, then $A = B$ (proved under standard Lean axioms).
-/
theorem theorem_B_eq_of_mul_eq_inv_union {G : Type u} [Group G] [Finite G] (A B : ConjClasses G)
    (h : A.carrier * B.carrier = A⁻¹.carrier ∪ B.carrier) (hA : A ≠ A⁻¹) : A = B := by
  suffices hmain : ∀ (n : ℕ) {H : Type u} [Group H] [Finite H], Nat.card H = n →
      ∀ (D₁ D₂ : ConjClasses H),
        D₁.carrier * D₂.carrier = D₁⁻¹.carrier ∪ D₂.carrier → D₁ ≠ D₁⁻¹ → D₁ = D₂ from
    hmain (Nat.card G) rfl A B h hA
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H _ _ hn D₁ D₂ hD hD₁_real; by_contra hne
    have hD₁1 : D₁ ≠ 1 := by rintro rfl; exact hD₁_real ConjClasses.inv_one.symm
    have hD₁i1 : D₁⁻¹ ≠ 1 := fun heq ↦ hD₁1 (by rw [← inv_inv D₁, heq, ConjClasses.inv_one])
    have hD₂1 : D₂ ≠ 1 := by
      rintro rfl; rw [carrier_one, mul_one] at hD; obtain ⟨a, ha⟩ := carrier_nonempty D₁
      rcases (hD ▸ ha : a ∈ D₁⁻¹.carrier ∪ (1 : Set H)) with ha_inv | ha_1
      · exact hD₁_real ((ConjClasses.mem_carrier_iff_mk_eq.mp ha).symm.trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp ha_inv))
      · exact hD₁1 (one_mem_carrier_iff.mp ((ha_1 : a = 1) ▸ ha))
    have hD₂i1 : D₂⁻¹ ≠ 1 := fun heq ↦ hD₂1 (by rw [← inv_inv D₂, heq, ConjClasses.inv_one])
    have hD₂_ne_D₁i : D₂ ≠ D₁⁻¹ := by
      rintro rfl; obtain ⟨a, ha⟩ := carrier_nonempty D₁
      exact hD₁i1 (one_mem_carrier_iff.mp (by simpa using (hD ▸ ⟨a, ha, a⁻¹,
        by simpa [ConjClasses.mem_carrier_inv_iff] using ha, mul_inv_cancel a⟩ :
          (1 : H) ∈ D₁⁻¹.carrier ∪ D₁⁻¹.carrier)))
    have hih : ∀ (m : ℕ), m < Nat.card H → ∀ {H' : Type u} [Group H'] [Finite H'],
        Nat.card H' = m → ∀ (D₁' D₂' : ConjClasses H'),
          D₁'.carrier * D₂'.carrier = D₁'⁻¹.carrier ∪ D₂'.carrier → D₁' ≠ D₁'⁻¹ → D₁' = D₂' :=
      fun m hm H' _ _ hm' ↦ ih m (hn ▸ hm) hm'
    by_cases hD₂_real : D₂ = D₂⁻¹
    · exact theorem_B_case1_contradiction hih hD hD₁_real hne hD₁1 hD₁i1 hD₂1 hD₂_ne_D₁i hD₂_real
    · exact theorem_B_case2_contradiction hih hD hD₁_real hne hD₁1 hD₁i1 hD₂1 hD₂i1
        hD₂_ne_D₁i hD₂_real

/-- If $A$ and $B$ are conjugacy classes of a finite group $G$ satisfying
$A B = A^{-1} \cup B$ with $A \neq A^{-1}$, then $A = B$, $\langle A \rangle$ is solvable, and
there exists a prime $p$ such that all elements of $A$ are $p$-elements and $\langle A \rangle$ is
$p$-nilpotent. -/
theorem theorem_B {G : Type u} [Group G] [Finite G] (A B : ConjClasses G)
    (h : A.carrier * B.carrier = A⁻¹.carrier ∪ B.carrier) (hA : A ≠ A⁻¹) :
    A = B ∧
      Group.IsSolvable (Subgroup.closure A.carrier) ∧
      ∃ p : ℕ, p.Prime ∧
        (∀ a ∈ A.carrier, Group.IsPrimePowerElement p a) ∧
        Group.IsPNilpotent p (Subgroup.closure A.carrier) := by
  have hAB : A = B := theorem_B_eq_of_mul_eq_inv_union A B h hA
  obtain ⟨x, hx⟩ := A.exists_rep
  have hsq : (ConjClasses.mk x).carrier * (ConjClasses.mk x).carrier =
      (ConjClasses.mk x).carrier ∪ (ConjClasses.mk x)⁻¹.carrier :=
    calc (ConjClasses.mk x).carrier * (ConjClasses.mk x).carrier
        = A.carrier * B.carrier := by rw [hx, ← hAB]
      _ = A⁻¹.carrier ∪ B.carrier := h
      _ = (ConjClasses.mk x).carrier ∪ (ConjClasses.mk x)⁻¹.carrier := by
        rw [hx, ← hAB, Set.union_comm]
  obtain ⟨hsolv, p, hp, hxp, hpnilp⟩ := theorem_3_1 x hsq
  rw [hx] at hsolv hpnilp
  refine ⟨hAB, hsolv, p, hp, fun a ha ↦ ?_, hpnilp⟩
  have hconj : IsConj x a := ConjClasses.mk_eq_mk_iff_isConj.mp
    (hx.trans (ConjClasses.mem_carrier_iff_mk_eq.mp ha).symm)
  obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
  exact Group.isPrimePowerElement_conj hxp g

end TheoremBEq

/-! ### 3. Concrete Order-21 Non-Vacuity Witness -/

section TheoremBWitness

/-- Concrete non-vacuity witness in the non-abelian group `group21` of order `21`:
`A := group21ClassA` and `B := group21ClassA` satisfy `A * B = A⁻¹ ∪ B` and `A ≠ A⁻¹`, and
`⟨A⟩` is solvable (elementary abelian of order `7`) and `7`-nilpotent with all elements of `A`
having order `7`. -/
theorem group21ClassA_theorem_B_witness :
    Nat.card group21 = 21 ∧ ¬ IsMulCommutative group21 ∧ group21ClassA ≠ group21ClassA⁻¹ ∧
      group21ClassA.carrier * group21ClassA.carrier =
        group21ClassA⁻¹.carrier ∪ group21ClassA.carrier ∧
      group21ClassA = group21ClassA ∧ Group.IsSolvable (Subgroup.closure group21ClassA.carrier) ∧
      Nat.Prime 7 ∧ (∀ a ∈ group21ClassA.carrier, Group.IsPrimePowerElement 7 a) ∧
      Group.IsPNilpotent 7 (Subgroup.closure group21ClassA.carrier) := by
  obtain ⟨hcard, hnc, x, -, hx, hne', hsq, hsolv, hp7, hxp, hpnilp⟩ :=
    group21ClassA_theorem_3_1_witness
  rw [hx] at hne' hsq hsolv hpnilp
  refine ⟨hcard, hnc, hne', by rw [hsq, Set.union_comm], rfl, hsolv, hp7, fun a ha ↦ ?_, hpnilp⟩
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
    (hx.trans (ConjClasses.mem_carrier_iff_mk_eq.mp ha).symm)
  exact Group.isPrimePowerElement_conj hxp g

end TheoremBWitness
end Papers.arxiv_2410_02393
