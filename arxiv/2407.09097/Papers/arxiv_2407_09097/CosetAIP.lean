module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.Algorithms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Positive Power of AIP on Abelian and Odd `2`-Nilpotent Coset-CSPs (Theorems 6.1 & 6.2)

This module proves the positive parts of Theorem 1.2 (`thm:mainPowerOnGroupCSPs`):
- **Theorem 6.1 (`thm_abelianSolvedByAIP`)**: for every finite Abelian group `Γ` and every arity
  `r`, the basic affine integer programming relaxation `AIP` solves `CSP(Γ^[r])`.
- **Theorem 6.2 (`thm_AIPsolvesOdd2nilpotent`)**: for every finite `2`-nilpotent group `Γ` of odd
  order and every arity `r`, `AIP` solves `CSP(Γ^[r])`, via the Baer Abelian group reduct
  `x ⊕ y = x * y * ⁅x, y⁆^((|Γ| - 1)/2)` and the `d(x, y, z) = x * y⁻¹ * z` iteration.
- An explicit non-Abelian `2`-nilpotent group of odd order `27` (`HeisenbergZ9Z3 ≅ ℤ₉ ⋊ ℤ₃`,
  witnessing the remark following Theorem 6.2).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset

/-! ### Theorem 6.1: AIP Solves All Abelian Coset-CSPs -/

private theorem prod_zpow_eq_zpow_sum_aip {α Γ : Type*} [CommGroup Γ] (s : Finset α) (g : Γ)
    (f : α → ℤ) : ∏ a ∈ s, g ^ f a = g ^ (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

private theorem mem_filter_classical {α : Type*} {s : Finset α} {p : α → Prop} {a : α} :
    a ∈ @Finset.filter α p (Classical.decPred p) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (Classical.decPred p) s a

/-- Soundness of `AIP`: every satisfiable CSP instance is accepted by `AIP`. -/
theorem InCSP.aipAccepts {L : Language.{0, 0}} {A B : Type} [L.Structure A]
    [L.Structure B] [Fintype A] (h : InCSP L A B) : AIPAccepts L A B := by
  classical
  obtain ⟨φ⟩ := inCSP_iff.mp h
  let Φ : IPVar L B A 1 → ℚ := fun
    | .lam X f => if ∀ x : X.1, f x = φ x.1 then 1 else 0
    | .mu _ b a => if a.1 = φ ∘ b.1 then 1 else 0
  rw [aipAccepts_iff]
  refine ⟨Φ, isAIPSolution_iff.mpr ⟨isIPSolution_iff.mpr ⟨?_, ?_, ?_⟩, fun v ↦ ?_⟩⟩
  · intro X
    let f₀ : X.1 → A := fun x ↦ φ x.1
    rw [Finset.sum_eq_single f₀]
    · simp [Φ, f₀]
    · intro f _ hne
      have hnot : ¬ ∀ x : X.1, f x = φ x.1 := fun hall ↦ hne (funext hall)
      simp only [Φ, hnot, ↓reduceIte]
    · intro hnot; exact absurd (mem_mapFinset X.1 f₀) hnot
  · intro X Y hYX g
    dsimp only
    by_cases hg : ∀ y : Y.1, g y = φ y.1
    · let f₀ : X.1 → A := fun x ↦ φ x.1
      have hf₀_res : (fun y : Y.1 ↦ f₀ ⟨y.1, hYX y.2⟩) = g := funext fun y ↦ (hg y).symm
      rw [Finset.sum_eq_single f₀]
      · simp [Φ, f₀, hg]
      · intro f hf hne
        have hnot : ¬ ∀ x : X.1, f x = φ x.1 := fun hall ↦ hne (funext hall)
        simp only [Φ, hnot, ↓reduceIte]
      · intro hnot
        rw [mem_filter_classical] at hnot
        exact absurd ⟨mem_mapFinset X.1 f₀, hf₀_res⟩ hnot
    · simp only [Φ, hg, ↓reduceIte]
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      rw [mem_filter_classical] at hf
      have hres := hf.2
      have hnot : ¬ ∀ x : X.1, f x = φ x.1 := fun hall ↦
        hg fun y ↦ by rw [← congrFun hres y]; exact hall ⟨y.1, hYX y.2⟩
      simp only [hnot, ↓reduceIte]
  · intro r R b idx f
    dsimp only
    let a₀ : {t : Fin r → A // RelMap R t} := ⟨φ ∘ b.1, φ.map_rel' R b.1 b.2⟩
    by_cases hf : ∀ x : (tupleImage b.1 idx).1, f x = φ x.1
    · have ha₀_mem : ∀ j : Fin 1, a₀.1 (idx j) = f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩ :=
        fun j ↦ (hf ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩).symm
      rw [Finset.sum_eq_single a₀]
      · simp [Φ, a₀, hf]
      · intro a _ hne
        have hnot : a.1 ≠ φ ∘ b.1 := fun h1 ↦ hne (Subtype.ext h1)
        simp only [Φ, hnot, ↓reduceIte]
      · intro hnot
        rw [mem_filter_classical] at hnot
        exact absurd ⟨mem_relTupleFinset R a₀, ha₀_mem⟩ hnot
    · simp only [Φ, hf, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [mem_filter_classical] at ha
      have ha_eq := ha.2
      have hnot : a.1 ≠ φ ∘ b.1 := by
        intro h1
        apply hf
        intro x
        obtain ⟨j, hj⟩ := (mem_tupleImage_iff b.1 idx x.1).mp x.2
        have hx : x = ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩ := Subtype.ext hj.symm
        rw [hx, ← ha_eq j, h1]
        rfl
      simp only [hnot, ↓reduceIte]
  · cases v <;> dsimp only [Φ] <;> split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

/-- **Theorem 6.1 (`thm:abelianSolvedByAIP`)**: For every finite Abelian group `Γ` and every arity
`r : ℕ`, the basic affine integer programming relaxation `AIP` solves `CSP(Γ^[r])`. -/
theorem thm_abelianSolvedByAIP (Γ : Type) [Fintype Γ] [CommGroup Γ] (r : ℕ) :
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    AIPSolves (CosetLang Γ r) Γ := by
  classical
  dsimp only
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  rw [aipSolves_iff]
  intro B _ _
  refine ⟨fun hacc ↦ ?_, InCSP.aipAccepts⟩
  rw [aipAccepts_iff] at hacc
  obtain ⟨Φ, hAIP⟩ := hacc
  obtain ⟨hIP, hInt⟩ := isAIPSolution_iff.mp hAIP
  obtain ⟨hB1, _, hB3⟩ := isIPSolution_iff.mp hIP
  choose z hz using hInt
  let sing (x : B) : {Z : Finset B // Z.card ≤ 1} := ⟨{x}, by simp⟩
  let constMap (x : B) (γ : Γ) : (sing x).1 → Γ := fun _ ↦ γ
  let h : B → Γ := fun x ↦ ∏ γ : Γ, γ ^ z (.lam (sing x) (constMap x γ))
  have hsum_sing : ∀ x : B, ∑ γ : Γ, z (.lam (sing x) (constMap x γ)) = 1 := by
    intro x
    have hq : ((∑ γ : Γ, z (.lam (sing x) (constMap x γ)) : ℤ) : ℚ) = 1 := by
      push_cast
      have h1 := hB1 (sing x)
      rw [← h1]
      refine Finset.sum_bij (fun γ _ ↦ constMap x γ) (fun _ _ ↦ mem_mapFinset _ _) ?_ ?_ ?_
      · intro γ₁ _ γ₂ _ heq
        exact congrFun heq ⟨x, Finset.mem_singleton_self x⟩
      · intro f _
        refine ⟨f ⟨x, Finset.mem_singleton_self x⟩, Finset.mem_univ _, funext fun y ↦ ?_⟩
        have hy : y = ⟨x, Finset.mem_singleton_self x⟩ :=
          Subtype.ext (Finset.mem_singleton.mp y.2)
        rw [hy]
      · intro γ _; exact (hz _).symm
    exact_mod_cast hq
  rw [inCSP_iff]
  refine ⟨{ toFun := h
            map_fun' := fun fn ↦ isEmptyElim fn
            map_rel' := fun {k} R b hb ↦ ?_ }⟩
  have hk1 : 1 ≤ k := R.2.1
  obtain ⟨Δ, δ, hR_eq⟩ := isRightCoset_iff.mp R.2.2.2
  have hmu_coord : ∀ (j : Fin k) (γ : Γ),
      ∑ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).filter (fun a ↦ a.1 j = γ),
        z (.mu R ⟨b, hb⟩ a) = z (.lam (sing (b j)) (constMap (b j) γ)) := by
    intro j γ
    let idx : Fin 1 → Fin k := fun _ ↦ j
    have hti : tupleImage b idx = sing (b j) := by
      apply Subtype.ext
      ext y
      simp [mem_tupleImage_iff, sing, idx, eq_comm]
    let f : (tupleImage b idx).1 → Γ := fun _ ↦ γ
    have hlam_eq : Φ (.lam (tupleImage b idx) f) = Φ (.lam (sing (b j)) (constMap (b j) γ)) := by
      have haux : ∀ (Z : {Z : Finset B // Z.card ≤ 1}), Z = sing (b j) →
          Φ (.lam Z (fun _ ↦ γ)) = Φ (.lam (sing (b j)) (constMap (b j) γ)) := by
        rintro _ rfl; rfl
      exact haux (tupleImage b idx) hti
    have h3 := hB3 R ⟨b, hb⟩ idx f
    rw [hlam_eq] at h3
    have h3' : ∑ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).filter (fun a ↦ a.1 j = γ),
        Φ (.mu R ⟨b, hb⟩ a) = Φ (.lam (sing (b j)) (constMap (b j) γ)) := by
      rw [← h3]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext a
      simp [idx, f]
    have hq : ((∑ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).filter (fun a ↦ a.1 j = γ),
        z (.mu R ⟨b, hb⟩ a) : ℤ) : ℚ) = ((z (.lam (sing (b j)) (constMap (b j) γ)) : ℤ) : ℚ) := by
      push_cast
      rw [← hz, ← h3']
      exact Finset.sum_congr rfl fun a _ ↦ (hz _).symm
    exact_mod_cast hq
  have hsum_mu : ∑ a ∈ relTupleFinset (L := CosetLang Γ r) (A := Γ) R, z (.mu R ⟨b, hb⟩ a) = 1 := by
    let j₀ : Fin k := ⟨0, hk1⟩
    rw [← hsum_sing (b j₀)]
    simp_rw [← hmu_coord j₀]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a ↦ a.1 j₀) (fun _ _ ↦ Finset.mem_univ _)]
  have hcoord : ∀ j : Fin k, h (b j) =
      ∏ a ∈ relTupleFinset (L := CosetLang Γ r) (A := Γ) R, a.1 j ^ z (.mu R ⟨b, hb⟩ a) := by
    intro j
    change ∏ γ : Γ, γ ^ z (.lam (sing (b j)) (constMap (b j) γ)) = _
    simp_rw [← hmu_coord j, ← prod_zpow_eq_zpow_sum_aip]
    have hcongr : ∀ γ : Γ,
        ∏ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).filter (fun a ↦ a.1 j = γ),
          γ ^ z (.mu R ⟨b, hb⟩ a) =
        ∏ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).filter (fun a ↦ a.1 j = γ),
          a.1 j ^ z (.mu R ⟨b, hb⟩ a) := fun γ ↦
      Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    simp_rw [hcongr]
    exact Finset.prod_fiberwise_of_maps_to
      (g := fun a : {t : Fin k → Γ // RelMap (M := Γ) R t} ↦ a.1 j)
      (fun _ _ ↦ Finset.mem_univ _) _
  have hpi_zpow : ∀ (t : Fin k → Γ) (m : ℤ) (j : Fin k), (t ^ m) j = (t j) ^ m := by
    intro t m j
    cases m <;> simp
  have htuple : (h ∘ b) = ∏ a ∈ relTupleFinset (L := CosetLang Γ r) (A := Γ) R,
      a.1 ^ z (.mu R ⟨b, hb⟩ a) := by
    funext j
    simp only [Function.comp_apply, Finset.prod_apply, hpi_zpow]
    exact hcoord j
  change (h ∘ b) ∈ R.1
  rw [hR_eq, htuple]
  have hd_ex : ∀ a ∈ relTupleFinset (L := CosetLang Γ r) (A := Γ) R,
      ∃ d ∈ Δ, d * δ = a.1 := by
    intro a _
    have ha : a.1 ∈ (fun d ↦ d * δ) '' (Δ : Set (Fin k → Γ)) := by
      rw [← hR_eq]; exact a.2
    exact ha
  choose d hd_mem hd_eq using hd_ex
  have hsplit : ∏ a ∈ relTupleFinset (L := CosetLang Γ r) (A := Γ) R, a.1 ^ z (.mu R ⟨b, hb⟩ a) =
      (∏ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).attach,
        d a.1 a.2 ^ z (.mu R ⟨b, hb⟩ a.1)) * δ := by
    have h1 : ∏ a ∈ relTupleFinset (L := CosetLang Γ r) (A := Γ) R, a.1 ^ z (.mu R ⟨b, hb⟩ a) =
        ∏ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).attach,
          (d a.1 a.2 * δ) ^ z (.mu R ⟨b, hb⟩ a.1) := by
      rw [← Finset.prod_attach]
      exact Finset.prod_congr rfl fun a _ ↦ by rw [hd_eq a.1 a.2]
    rw [h1]
    simp_rw [mul_zpow, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum_aip]
    have hsum_att : ∑ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).attach,
        z (.mu R ⟨b, hb⟩ a.1) = 1 := by
      rw [Finset.sum_attach (f := fun a ↦ z (.mu R ⟨b, hb⟩ a))]
      exact hsum_mu
    rw [hsum_att, zpow_one]
  rw [hsplit]
  refine ⟨∏ a ∈ (relTupleFinset (L := CosetLang Γ r) (A := Γ) R).attach,
      d a.1 a.2 ^ z (.mu R ⟨b, hb⟩ a.1), ?_, rfl⟩
  exact Δ.prod_mem fun a _ ↦ Δ.zpow_mem (hd_mem a.1 a.2) _

/-! ### Theorem 6.2: Odd-Order `2`-Nilpotent Groups via the Baer Trick -/

/-- Group commutator `grpComm x y = x * y * x⁻¹ * y⁻¹`. -/
@[expose]
def grpComm {Γ : Type*} [Group Γ] (x y : Γ) : Γ :=
  x * y * x⁻¹ * y⁻¹

/-- A group `Γ` is **`2`-nilpotent** if every commutator `grpComm x y` lies in the center of `Γ`. -/
def IsTwoNilpotent (Γ : Type*) [Group Γ] : Prop :=
  ∀ x y z : Γ, grpComm x y * z = z * grpComm x y

/-- Unfolding lemma for `IsTwoNilpotent`. -/
theorem isTwoNilpotent_iff {Γ : Type*} [Group Γ] :
    IsTwoNilpotent Γ ↔ ∀ x y z : Γ, grpComm x y * z = z * grpComm x y := Iff.rfl

private theorem comm_mul_left_of_twoNilpotent {Γ : Type*} [Group Γ] (h2 : IsTwoNilpotent Γ)
    (a b c : Γ) : grpComm (a * b) c = grpComm a c * grpComm b c := by
  have hc : grpComm b c * a⁻¹ = a⁻¹ * grpComm b c := h2 b c a⁻¹
  simp only [grpComm] at hc ⊢
  calc a * b * c * (a * b)⁻¹ * c⁻¹
      = a * (b * c * b⁻¹ * c⁻¹) * c * a⁻¹ * c⁻¹ := by group
    _ = a * (b * c * b⁻¹ * c⁻¹) * a⁻¹ * a * c * a⁻¹ * c⁻¹ := by group
    _ = a * (a⁻¹ * (b * c * b⁻¹ * c⁻¹)) * a * c * a⁻¹ * c⁻¹ := by
        rw [mul_assoc a (b * c * b⁻¹ * c⁻¹) a⁻¹, hc]
    _ = (b * c * b⁻¹ * c⁻¹) * (a * c * a⁻¹ * c⁻¹) := by group
    _ = (a * c * a⁻¹ * c⁻¹) * (b * c * b⁻¹ * c⁻¹) := h2 b c (a * c * a⁻¹ * c⁻¹)

private theorem comm_mul_right_of_twoNilpotent {Γ : Type*} [Group Γ] (h2 : IsTwoNilpotent Γ)
    (a b c : Γ) : grpComm a (b * c) = grpComm a b * grpComm a c := by
  have hinv : ∀ x y : Γ, (grpComm x y)⁻¹ = grpComm y x := fun x y ↦ by
    simp only [grpComm]; group
  have h1 := congrArg Inv.inv (comm_mul_left_of_twoNilpotent h2 b c a)
  rw [mul_inv_rev, hinv, hinv, hinv] at h1
  rw [h1]
  exact h2 a c (grpComm a b)

private theorem comm_central_left {Γ : Type*} [Group Γ] {c : Γ} (hc : ∀ x, c * x = x * c)
    (x : Γ) : grpComm c x = 1 := by
  simp only [grpComm, hc x]; group

private theorem comm_central_right {Γ : Type*} [Group Γ] {c : Γ} (hc : ∀ x, c * x = x * c)
    (x : Γ) : grpComm x c = 1 := by
  simp only [grpComm, ← hc x]; group

private theorem central_pow {Γ : Type*} [Group Γ] {c : Γ} (hc : ∀ z, c * z = z * c) (n : ℕ)
    (z : Γ) : c ^ n * z = z * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, hc z, ← mul_assoc, ih, mul_assoc]

/-- Type alias carrying the Baer Abelian group structure `x ⊕ y = x * y * grpComm x y^((|Γ|-1)/2)`
on a finite `2`-nilpotent group `Γ` of odd order. -/
structure BaerAbelian (Γ : Type*) where
  /-- Underlying element of `Γ`. -/
  val : Γ

private def baerEquiv (Γ : Type*) : BaerAbelian Γ ≃ Γ where
  toFun := BaerAbelian.val
  invFun := BaerAbelian.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private noncomputable def baerCommGroup {Γ : Type*} [Fintype Γ] [Group Γ]
    (h2 : IsTwoNilpotent Γ) (hodd : Odd (Fintype.card Γ)) : CommGroup (BaerAbelian Γ) :=
  let e : ℕ := (Fintype.card Γ - 1) / 2
  have he : 2 * e + 1 = Fintype.card Γ := by
    obtain ⟨k, hk⟩ := hodd; omega
  have hpow_m : ∀ x : Γ, x ^ (2 * e + 1) = 1 := fun x ↦ by rw [he]; exact pow_card_eq_one
  have hcomm_inv : ∀ x y : Γ, (grpComm x y)⁻¹ = grpComm y x := fun x y ↦ by
    simp only [grpComm]; group
  have hcomm_pow : ∀ x y : Γ, (grpComm x y)⁻¹ * grpComm y x ^ e = grpComm x y ^ e := fun x y ↦ by
    rw [← hcomm_inv x y, inv_pow]
    have hm : grpComm x y ^ e * grpComm x y ^ e * grpComm x y = 1 := by
      have h := hpow_m (grpComm x y)
      rw [two_mul, pow_succ, pow_add] at h
      exact h
    calc (grpComm x y)⁻¹ * (grpComm x y ^ e)⁻¹
        = (grpComm x y ^ e * grpComm x y)⁻¹ := by group
      _ = grpComm x y ^ e := inv_eq_of_mul_eq_one_left (by rwa [← mul_assoc])
  { mul := fun a b ↦ ⟨a.val * b.val * grpComm a.val b.val ^ e⟩
    one := ⟨1⟩
    inv := fun a ↦ ⟨a.val⁻¹⟩
    mul_assoc := fun a b c ↦ by
      apply congrArg BaerAbelian.mk
      change a.val * b.val * grpComm a.val b.val ^ e * c.val *
          grpComm (a.val * b.val * grpComm a.val b.val ^ e) c.val ^ e =
        a.val * (b.val * c.val * grpComm b.val c.val ^ e) *
          grpComm a.val (b.val * c.val * grpComm b.val c.val ^ e) ^ e
      have hc1 : ∀ z, grpComm a.val b.val ^ e * z = z * grpComm a.val b.val ^ e :=
        central_pow (h2 a.val b.val) e
      have hc2 : ∀ z, grpComm b.val c.val ^ e * z = z * grpComm b.val c.val ^ e :=
        central_pow (h2 b.val c.val) e
      rw [comm_mul_left_of_twoNilpotent h2, comm_central_left hc1, mul_one,
        comm_mul_left_of_twoNilpotent h2,
        comm_mul_right_of_twoNilpotent h2, comm_central_right hc2, mul_one,
        comm_mul_right_of_twoNilpotent h2]
      have hmul_pow : ∀ u v : Γ, (∀ z, u * z = z * u) → (u * v) ^ e = u ^ e * v ^ e :=
        fun u v hu ↦ Commute.mul_pow (hu v) e
      rw [hmul_pow (grpComm a.val c.val) (grpComm b.val c.val) (h2 a.val c.val),
        hmul_pow (grpComm a.val b.val) (grpComm a.val c.val) (h2 a.val b.val)]
      calc a.val * b.val * grpComm a.val b.val ^ e * c.val *
              (grpComm a.val c.val ^ e * grpComm b.val c.val ^ e)
          = a.val * b.val * (grpComm a.val b.val ^ e * c.val) *
              (grpComm a.val c.val ^ e * grpComm b.val c.val ^ e) := by group
        _ = a.val * b.val * (c.val * grpComm a.val b.val ^ e) *
              (grpComm a.val c.val ^ e * grpComm b.val c.val ^ e) := by rw [hc1 c.val]
        _ = a.val * b.val * c.val * (grpComm a.val b.val ^ e * grpComm a.val c.val ^ e) *
              grpComm b.val c.val ^ e := by group
        _ = a.val * b.val * c.val * grpComm b.val c.val ^ e *
              (grpComm a.val b.val ^ e * grpComm a.val c.val ^ e) := by
            rw [mul_assoc (a.val * b.val * c.val),
              ← hc2 (grpComm a.val b.val ^ e * grpComm a.val c.val ^ e), ← mul_assoc]
        _ = a.val * (b.val * c.val * grpComm b.val c.val ^ e) *
              (grpComm a.val b.val ^ e * grpComm a.val c.val ^ e) := by group
    one_mul := fun a ↦ by
      apply congrArg BaerAbelian.mk
      change 1 * a.val * grpComm 1 a.val ^ e = a.val
      simp [grpComm]
    mul_one := fun a ↦ by
      apply congrArg BaerAbelian.mk
      change a.val * 1 * grpComm a.val 1 ^ e = a.val
      simp [grpComm]
    inv_mul_cancel := fun a ↦ by
      apply congrArg BaerAbelian.mk
      change a.val⁻¹ * a.val * grpComm a.val⁻¹ a.val ^ e = 1
      simp [grpComm]
    mul_comm := fun a b ↦ by
      apply congrArg BaerAbelian.mk
      have hba : b.val * a.val = a.val * b.val * (grpComm a.val b.val)⁻¹ := by
        have hinv' : (grpComm a.val b.val)⁻¹ * (a.val * b.val) =
            (a.val * b.val) * (grpComm a.val b.val)⁻¹ := by
          have h := h2 a.val b.val (a.val * b.val)
          calc (grpComm a.val b.val)⁻¹ * (a.val * b.val)
              = (grpComm a.val b.val)⁻¹ *
                  ((a.val * b.val) * grpComm a.val b.val * (grpComm a.val b.val)⁻¹) := by group
            _ = (grpComm a.val b.val)⁻¹ *
                  (grpComm a.val b.val * (a.val * b.val) * (grpComm a.val b.val)⁻¹) := by rw [h]
            _ = (a.val * b.val) * (grpComm a.val b.val)⁻¹ := by group
        calc b.val * a.val
            = (grpComm a.val b.val)⁻¹ * (a.val * b.val) := by simp only [grpComm]; group
          _ = (a.val * b.val) * (grpComm a.val b.val)⁻¹ := hinv'
      rw [hba, mul_assoc (a.val * b.val), hcomm_pow] }

/-- **Theorem 6.2 (`thm:AIPsolvesOdd2nilpotent`)**: For every finite `2`-nilpotent group `Γ` of odd
order and every arity `r : ℕ`, `AIP` solves `CSP(Γ^[r])`. -/
theorem thm_AIPsolvesOdd2nilpotent (Γ : Type) [Fintype Γ] [Group Γ]
    (h2 : IsTwoNilpotent Γ) (hodd : Odd (Fintype.card Γ)) (r : ℕ) :
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    AIPSolves (CosetLang Γ r) Γ := by
  classical
  dsimp only
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  let _ : CommGroup (BaerAbelian Γ) := baerCommGroup h2 hodd
  let _ : Fintype (BaerAbelian Γ) := Fintype.ofEquiv Γ (baerEquiv Γ).symm
  let _ : (CosetLang (BaerAbelian Γ) r).Structure (BaerAbelian Γ) :=
    cosetTemplate (BaerAbelian Γ) r
  let e : ℕ := (Fintype.card Γ - 1) / 2
  have hbaer_iter : ∀ x y z : Γ,
      let d (a b c : Γ) : Γ := a * b⁻¹ * c
      let s := d x y z
      let t := d z y x
      let u : ℕ → Γ := Nat.rec s (fun _ prev ↦ d prev t s)
      ∀ n : ℕ, u n = x * y⁻¹ * z * (grpComm x y⁻¹ * grpComm (x * y⁻¹) z) ^ n := by
    intro x y z d s t u n
    have hcs : s = (grpComm x y⁻¹ * grpComm (x * y⁻¹) z) * t := by
      have h1 : x * y⁻¹ = grpComm x y⁻¹ * (y⁻¹ * x) := by simp only [grpComm]; group
      have h2' : (x * y⁻¹) * z = grpComm (x * y⁻¹) z * (z * (x * y⁻¹)) := by
        simp only [grpComm]; group
      calc s = (x * y⁻¹) * z := rfl
        _ = grpComm (x * y⁻¹) z * (z * (grpComm x y⁻¹ * (y⁻¹ * x))) := by rw [h2', h1]
        _ = grpComm (x * y⁻¹) z * ((z * grpComm x y⁻¹) * (y⁻¹ * x)) := by group
        _ = grpComm (x * y⁻¹) z * ((grpComm x y⁻¹ * z) * (y⁻¹ * x)) := by rw [← h2 x y⁻¹ z]
        _ = (grpComm (x * y⁻¹) z * grpComm x y⁻¹) * t := by dsimp only [t, d]; group
        _ = (grpComm x y⁻¹ * grpComm (x * y⁻¹) z) * t := by rw [h2 (x * y⁻¹) z (grpComm x y⁻¹)]
    have hts : t⁻¹ * s = grpComm x y⁻¹ * grpComm (x * y⁻¹) z := by
      have hc : ∀ w, (grpComm x y⁻¹ * grpComm (x * y⁻¹) z) * w =
          w * (grpComm x y⁻¹ * grpComm (x * y⁻¹) z) := fun w ↦ by
        rw [mul_assoc, h2 (x * y⁻¹) z w, ← mul_assoc, h2 x y⁻¹ w, mul_assoc]
      rw [hcs, hc t, ← mul_assoc, inv_mul_cancel, one_mul]
    induction n with
    | zero => simp [u, s, d]
    | succ n ih =>
      change d (u n) t s = _
      rw [ih, pow_succ]
      simp only [d, mul_assoc]
      rw [hts]
  -- Every right coset of `(Γ, *)^k` is also a right coset of `(BaerAbelian Γ)^k`.
  have hcoset_baer : ∀ {k : ℕ} (S : Set (Fin k → Γ)),
      IsRightCoset S → IsRightCoset ((fun f j ↦ BaerAbelian.mk (f j)) '' S) := by
    intro k S hS
    obtain ⟨Δ, δ, rfl⟩ := isRightCoset_iff.mp hS
    let S₀ : Set (Fin k → Γ) := (fun x ↦ x * δ) '' (Δ : Set (Fin k → Γ))
    have hclosed_mul : ∀ {a b c : Fin k → Γ}, a ∈ S₀ → b ∈ S₀ → c ∈ S₀ → a * b⁻¹ * c ∈ S₀ := by
      rintro a b c ⟨da, hda, rfl⟩ ⟨db, hdb, rfl⟩ ⟨dc, hdc, rfl⟩
      refine ⟨da * db⁻¹ * dc, Δ.mul_mem (Δ.mul_mem hda (Δ.inv_mem hdb)) hdc, ?_⟩
      funext j; simp [mul_assoc]
    let S' : Set (Fin k → BaerAbelian Γ) := (fun f j ↦ BaerAbelian.mk (f j)) '' S₀
    have hclosed_baer : ∀ {x y z : Fin k → BaerAbelian Γ},
        x ∈ S' → y ∈ S' → z ∈ S' → x * y⁻¹ * z ∈ S' := by
      rintro x y z ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
      let s : Fin k → Γ := a * b⁻¹ * c
      let t_v : Fin k → Γ := c * b⁻¹ * a
      have hs : s ∈ S₀ := hclosed_mul ha hb hc
      have ht_v : t_v ∈ S₀ := hclosed_mul hc hb ha
      let u : ℕ → Fin k → Γ := Nat.rec s (fun _ prev ↦ prev * t_v⁻¹ * s)
      have hu : ∀ n, u n ∈ S₀ := fun n ↦ by
        induction n with
        | zero => exact hs
        | succ n ih => exact hclosed_mul ih ht_v hs
      refine ⟨u e, hu e, funext fun j ↦ ?_⟩
      have hj := hbaer_iter (a j) (b j) (c j) e
      have hu_j : ∀ n, u n j = (Nat.rec (a j * (b j)⁻¹ * c j)
          (fun _ prev ↦ prev * (c j * (b j)⁻¹ * a j)⁻¹ * (a j * (b j)⁻¹ * c j)) n : Γ) := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          change u m j * (t_v j)⁻¹ * s j = _
          rw [ih]; rfl
      apply congrArg BaerAbelian.mk
      change u e j = (a j * (b j)⁻¹ * grpComm (a j) (b j)⁻¹ ^ e) * c j *
        grpComm (a j * (b j)⁻¹ * grpComm (a j) (b j)⁻¹ ^ e) (c j) ^ e
      dsimp only at hj
      rw [hu_j e, hj]
      have hc1 : ∀ w, grpComm (a j) (b j)⁻¹ ^ e * w = w * grpComm (a j) (b j)⁻¹ ^ e :=
        central_pow (h2 (a j) (b j)⁻¹) e
      rw [comm_mul_left_of_twoNilpotent h2 (a j * (b j)⁻¹) (grpComm (a j) (b j)⁻¹ ^ e) (c j),
        comm_central_left hc1, mul_one,
        Commute.mul_pow (h2 (a j) (b j)⁻¹ (grpComm (a j * (b j)⁻¹) (c j))) e]
      calc a j * (b j)⁻¹ * c j * (grpComm (a j) (b j)⁻¹ ^ e * grpComm (a j * (b j)⁻¹) (c j) ^ e)
          = a j * (b j)⁻¹ * (c j * grpComm (a j) (b j)⁻¹ ^ e) *
              grpComm (a j * (b j)⁻¹) (c j) ^ e := by group
        _ = a j * (b j)⁻¹ * (grpComm (a j) (b j)⁻¹ ^ e * c j) *
              grpComm (a j * (b j)⁻¹) (c j) ^ e := by rw [← hc1 (c j)]
        _ = a j * (b j)⁻¹ * grpComm (a j) (b j)⁻¹ ^ e * c j *
              grpComm (a j * (b j)⁻¹) (c j) ^ e := by group
    let γ : Fin k → BaerAbelian Γ := fun j ↦ BaerAbelian.mk (δ j)
    have hγ : γ ∈ S' := ⟨δ, ⟨1, Δ.one_mem, one_mul δ⟩, rfl⟩
    let K : Subgroup (Fin k → BaerAbelian Γ) :=
      { carrier := {α | α * γ ∈ S'}
        one_mem' := by simpa using hγ
        mul_mem' := fun {α β} hα hβ ↦ by
          have h := hclosed_baer hα hγ hβ
          have heq : (α * γ) * γ⁻¹ * (β * γ) = (α * β) * γ := by group
          rwa [heq] at h
        inv_mem' := fun {α} hα ↦ by
          have h := hclosed_baer hγ hα hγ
          have heq : γ * (α * γ)⁻¹ * γ = α⁻¹ * γ := by group
          rwa [heq] at h }
    rw [isRightCoset_iff]
    refine ⟨K, γ, ?_⟩
    ext x
    constructor
    · intro hx
      refine ⟨x * γ⁻¹, ?_, by simp [mul_assoc]⟩
      change (x * γ⁻¹) * γ ∈ S'
      rw [inv_mul_cancel_right]
      exact hx
    · rintro ⟨α, hα, rfl⟩
      exact hα
  -- Transfer any `CosetLang Γ r` instance `B` to `CosetLang (BaerAbelian Γ) r` and apply Thm 6.1.
  rw [aipSolves_iff]
  intro B _ _
  refine ⟨fun hacc ↦ ?_, InCSP.aipAccepts⟩
  rw [aipAccepts_iff] at hacc
  let toBaerRel {k : ℕ} (R : (CosetLang Γ r).Relations k) :
      (CosetLang (BaerAbelian Γ) r).Relations k :=
    ⟨(fun f j ↦ BaerAbelian.mk (f j)) '' R.1, R.2.1, R.2.2.1, hcoset_baer R.1 R.2.2.2⟩
  let _ : (CosetLang (BaerAbelian Γ) r).Structure B :=
    { funMap := fun fn ↦ isEmptyElim fn
      RelMap := fun {k} R' t ↦
        ∃ R : (CosetLang Γ r).Relations k, toBaerRel R = R' ∧ RelMap (M := B) R t }
  have hbaer_acc : AIPAccepts (CosetLang (BaerAbelian Γ) r) (BaerAbelian Γ) B := by
    rw [aipAccepts_iff]
    obtain ⟨Φ, hAIP⟩ := hacc
    obtain ⟨hIP, hInt⟩ := isAIPSolution_iff.mp hAIP
    obtain ⟨hB1, hB2, hB3⟩ := isIPSolution_iff.mp hIP
    let Ψ : IPVar (CosetLang (BaerAbelian Γ) r) B (BaerAbelian Γ) 1 → ℚ := fun
      | .lam X f => Φ (.lam X (fun x ↦ (f x).val))
      | .mu _ b a =>
          Φ (.mu b.2.choose ⟨b.1, b.2.choose_spec.2⟩
            ⟨fun j ↦ (a.1 j).val, by
              have hmemR : a.1 ∈ (toBaerRel b.2.choose).1 := by
                rw [b.2.choose_spec.1]
                exact a.2
              obtain ⟨t, ht, heq⟩ := hmemR
              have : (fun j ↦ (a.1 j).val) = t :=
                funext fun j ↦ congrArg BaerAbelian.val (congrFun heq.symm j)
              change (fun j ↦ (a.1 j).val) ∈ b.2.choose.1
              rwa [this]⟩)
    refine ⟨Ψ, isAIPSolution_iff.mpr ⟨isIPSolution_iff.mpr ⟨?_, ?_, ?_⟩, fun v ↦ ?_⟩⟩
    · intro X
      rw [← hB1 X]
      refine Finset.sum_bij (fun f _ x ↦ (f x).val) (fun _ _ ↦ mem_mapFinset _ _)
        (fun f₁ _ f₂ _ h ↦ funext fun x ↦ by
          apply congrArg BaerAbelian.mk (congrFun h x))
        (fun g _ ↦ ⟨fun x ↦ BaerAbelian.mk (g x), mem_mapFinset _ _, rfl⟩) (fun _ _ ↦ rfl)
    · intro X Y hYX g
      dsimp only
      change _ = Φ (.lam Y (fun y ↦ (g y).val))
      rw [← hB2 X Y hYX (fun y ↦ (g y).val)]
      refine Finset.sum_bij (fun f _ x ↦ (f x).val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro f hf
        rw [mem_filter_classical] at hf ⊢
        refine ⟨mem_mapFinset _ _, funext fun y ↦ ?_⟩
        exact congrArg BaerAbelian.val (congrFun hf.2 y)
      · intro f₁ _ f₂ _ h
        exact funext fun x ↦ congrArg BaerAbelian.mk (congrFun h x)
      · intro f hf
        rw [mem_filter_classical] at hf
        refine ⟨fun x ↦ BaerAbelian.mk (f x), ?_, rfl⟩
        rw [mem_filter_classical]
        refine ⟨mem_mapFinset _ _, ?_⟩
        ext y
        exact congrArg BaerAbelian.mk (congrFun hf.2 y)
    · intro k R' b idx f
      dsimp only
      let R := b.2.choose
      have hR_eq : toBaerRel R = R' := b.2.choose_spec.1
      have hb_R : RelMap (M := B) R b.1 := b.2.choose_spec.2
      change _ = Φ (.lam (tupleImage b.1 idx) (fun x ↦ (f x).val))
      rw [← hB3 R ⟨b.1, hb_R⟩ idx (fun x ↦ (f x).val)]
      refine Finset.sum_bij (fun a _ ↦
        ⟨fun j ↦ (a.1 j).val, by
          have hmem : a.1 ∈ (toBaerRel R).1 := by rw [hR_eq]; exact a.2
          obtain ⟨t, ht, heq⟩ := hmem
          have : (fun j ↦ (a.1 j).val) = t :=
            funext fun j ↦ congrArg BaerAbelian.val (congrFun heq.symm j)
          change (fun j ↦ (a.1 j).val) ∈ R.1
          rwa [this]⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro a ha
        rw [mem_filter_classical] at ha ⊢
        refine ⟨mem_relTupleFinset _ _, fun j ↦ ?_⟩
        exact congrArg BaerAbelian.val (ha.2 j)
      · intro a₁ _ a₂ _ h
        apply Subtype.ext
        funext j
        exact congrArg BaerAbelian.mk (congrFun (congrArg Subtype.val h) j)
      · intro a ha
        rw [mem_filter_classical] at ha
        refine ⟨⟨fun j ↦ BaerAbelian.mk (a.1 j), by
          change (fun j ↦ BaerAbelian.mk (a.1 j)) ∈ R'.1
          rw [← hR_eq]
          exact ⟨a.1, a.2, rfl⟩⟩, ?_, rfl⟩
        rw [mem_filter_classical]
        exact ⟨mem_relTupleFinset _ _, fun j ↦ congrArg BaerAbelian.mk (ha.2 j)⟩
    · cases v with
      | lam X f => exact hInt (.lam X _)
      | mu R' b a => exact hInt (.mu _ _ _)
  have hbaer_csp : InCSP (CosetLang (BaerAbelian Γ) r) (BaerAbelian Γ) B :=
    (aipSolves_iff.mp (thm_abelianSolvedByAIP (BaerAbelian Γ) r) B).mp hbaer_acc
  obtain ⟨φ⟩ := inCSP_iff.mp hbaer_csp
  rw [inCSP_iff]
  refine ⟨{ toFun := fun x ↦ (φ x).val
            map_fun' := fun fn ↦ isEmptyElim fn
            map_rel' := fun {k} R b hb ↦ ?_ }⟩
  have hrel' : RelMap (M := B) (toBaerRel R) b := ⟨R, rfl, hb⟩
  have hmap := φ.map_rel' (toBaerRel R) b hrel'
  obtain ⟨t, ht, heq⟩ := hmap
  have hfun : (fun j ↦ (φ (b j)).val) = t :=
    funext fun j ↦ congrArg BaerAbelian.val (congrFun heq.symm j)
  change (fun j ↦ (φ (b j)).val) ∈ R.1
  rwa [hfun]

/-! ### Explicit Non-Abelian `2`-Nilpotent Odd-Order Witness: `ℤ₉ ⋊ ℤ₃` (Order `27`) -/

/-- The semidirect product `ℤ₉ ⋊ ℤ₃` (order `27`), multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ + a₂ + 3 * b₁ * a₂, b₁ + b₂)`. -/
@[ext]
structure SemidirectZ9Z3 where
  /-- First coordinate in `ZMod 9`. -/
  fst : ZMod 9
  /-- Second coordinate in `ZMod 3`. -/
  snd : ZMod 3
  deriving DecidableEq

/-- Equivalence between `SemidirectZ9Z3` and `ZMod 9 × ZMod 3`. -/
def semidirectZ9Z3Equiv : SemidirectZ9Z3 ≃ ZMod 9 × ZMod 3 where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSemidirectZ9Z3 : Fintype SemidirectZ9Z3 :=
  Fintype.ofEquiv (ZMod 9 × ZMod 3) semidirectZ9Z3Equiv.symm

/-- Embedding `ZMod 3 → ZMod 9` via `3 * z.val`. -/
def lift3 (b : ZMod 3) : ZMod 9 := (3 * b.val : ℕ)

private theorem lift3_add (b₁ b₂ : ZMod 3) : lift3 (b₁ + b₂) = lift3 b₁ + lift3 b₂ := by
  fin_cases b₁ <;> fin_cases b₂ <;> decide

private theorem lift3_zero : lift3 0 = 0 := by decide

private theorem lift3_neg (b : ZMod 3) : lift3 (-b) = -lift3 b := by
  fin_cases b <;> decide

/-- Group structure on `SemidirectZ9Z3 ≅ ℤ₉ ⋊ ℤ₃`. -/
instance instGroupSemidirectZ9Z3 : Group SemidirectZ9Z3 where
  mul x y := ⟨x.fst + y.fst + lift3 x.snd * y.fst, x.snd + y.snd⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.fst + lift3 x.snd * x.fst, -x.snd⟩
  mul_assoc x y z := by
    rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; rcases z with ⟨a₃, b₃⟩
    apply SemidirectZ9Z3.ext
    · change a₁ + a₂ + lift3 b₁ * a₂ + a₃ + lift3 (b₁ + b₂) * a₃ =
        a₁ + (a₂ + a₃ + lift3 b₂ * a₃) + lift3 b₁ * (a₂ + a₃ + lift3 b₂ * a₃)
      rw [lift3_add]
      have h0 : lift3 b₁ * lift3 b₂ = 0 := by fin_cases b₁ <;> fin_cases b₂ <;> decide
      calc a₁ + a₂ + lift3 b₁ * a₂ + a₃ + (lift3 b₁ + lift3 b₂) * a₃
          = a₁ + (a₂ + a₃ + lift3 b₂ * a₃) + lift3 b₁ * (a₂ + a₃) +
              (lift3 b₁ * lift3 b₂) * a₃ := by rw [h0]; ring
        _ = _ := by ring
    · exact add_assoc b₁ b₂ b₃
  one_mul x := by
    apply SemidirectZ9Z3.ext
    · change 0 + x.fst + lift3 0 * x.fst = x.fst
      rw [lift3_zero]; ring
    · exact zero_add x.snd
  mul_one x := by
    apply SemidirectZ9Z3.ext
    · change x.fst + 0 + lift3 x.snd * 0 = x.fst; ring
    · exact add_zero x.snd
  inv_mul_cancel x := by
    apply SemidirectZ9Z3.ext
    · change -x.fst + lift3 x.snd * x.fst + x.fst + lift3 (-x.snd) * x.fst = 0
      rw [lift3_neg]; ring
    · exact neg_add_cancel x.snd

/-- `SemidirectZ9Z3` is a non-Abelian `2`-nilpotent group of odd order `27`. -/
theorem semidirectZ9Z3_witness :
    Fintype.card SemidirectZ9Z3 = 27 ∧ Odd (Fintype.card SemidirectZ9Z3) ∧
      IsTwoNilpotent SemidirectZ9Z3 ∧
      ∃ x y : SemidirectZ9Z3, x * y ≠ y * x := by
  have hcard : Fintype.card SemidirectZ9Z3 = 27 := by
    rw [Fintype.card_congr semidirectZ9Z3Equiv]
    decide
  refine ⟨hcard, hcard ▸ ⟨13, rfl⟩, ?_, ⟨⟨1, 0⟩, ⟨0, 1⟩, by decide⟩⟩
  rw [isTwoNilpotent_iff]
  intro x y z
  rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; rcases z with ⟨a₃, b₃⟩
  have hmul : ∀ (x₁ x₂ : ZMod 9) (y₁ y₂ : ZMod 3),
      (⟨x₁, y₁⟩ : SemidirectZ9Z3) * ⟨x₂, y₂⟩ = ⟨x₁ + x₂ + lift3 y₁ * x₂, y₁ + y₂⟩ :=
    fun _ _ _ _ ↦ rfl
  have hinv : ∀ (x₁ : ZMod 9) (y₁ : ZMod 3),
      (⟨x₁, y₁⟩ : SemidirectZ9Z3)⁻¹ = ⟨-x₁ + lift3 y₁ * x₁, -y₁⟩ := fun _ _ ↦ rfl
  have h0 : ∀ u v : ZMod 3, lift3 u * lift3 v = 0 := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> decide
  have hcomm : grpComm (⟨a₁, b₁⟩ : SemidirectZ9Z3) ⟨a₂, b₂⟩ =
      ⟨lift3 b₁ * a₂ - lift3 b₂ * a₁, 0⟩ := by
    simp only [grpComm, hmul, hinv]
    apply SemidirectZ9Z3.ext
    · dsimp only
      simp only [lift3_add, lift3_neg]
      have h11 := h0 b₁ b₁; have h21 := h0 b₂ b₁; have h22 := h0 b₂ b₂
      calc a₁ + a₂ + lift3 b₁ * a₂ + (-a₁ + lift3 b₁ * a₁) +
              (lift3 b₁ + lift3 b₂) * (-a₁ + lift3 b₁ * a₁) + (-a₂ + lift3 b₂ * a₂) +
              (lift3 b₁ + lift3 b₂ + -lift3 b₁) * (-a₂ + lift3 b₂ * a₂)
          = (lift3 b₁ * a₂ - lift3 b₂ * a₁) +
              (lift3 b₁ * lift3 b₁) * a₁ + (lift3 b₂ * lift3 b₁) * a₁ +
              (lift3 b₂ * lift3 b₂) * a₂ := by ring
        _ = lift3 b₁ * a₂ - lift3 b₂ * a₁ := by rw [h11, h21, h22]; ring
    · change b₁ + b₂ + -b₁ + -b₂ = 0; ring
  rw [hcomm, hmul, hmul]
  apply SemidirectZ9Z3.ext
  · change (lift3 b₁ * a₂ - lift3 b₂ * a₁) + a₃ + lift3 0 * a₃ =
      a₃ + (lift3 b₁ * a₂ - lift3 b₂ * a₁) + lift3 b₃ * (lift3 b₁ * a₂ - lift3 b₂ * a₁)
    rw [lift3_zero]
    have h31 := h0 b₃ b₁; have h32 := h0 b₃ b₂
    calc (lift3 b₁ * a₂ - lift3 b₂ * a₁) + a₃ + 0 * a₃
        = a₃ + (lift3 b₁ * a₂ - lift3 b₂ * a₁) +
            (lift3 b₃ * lift3 b₁) * a₂ - (lift3 b₃ * lift3 b₂) * a₁ := by rw [h31, h32]; ring
      _ = a₃ + (lift3 b₁ * a₂ - lift3 b₂ * a₁) + lift3 b₃ * (lift3 b₁ * a₂ - lift3 b₂ * a₁) := by
          ring
  · change 0 + b₃ = b₃ + 0; ring

end Papers.arxiv_2407_09097
